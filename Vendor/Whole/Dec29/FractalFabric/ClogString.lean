import Vendor.Whole.Dec29.FractalFabric.ClogCost

/-!
# The flux string is the parity of the clogs, and its cost grows with its area

Tom, 2026-12-29: "Clogs make string / Test whether clogs along a long block give the flux string its cost, then try to prove it".

A closed block with any four sides, `SU(2)` at a coupling `β ≥ 0`, and any signs `b` on its faces; one unit of flux through the short sheet is one choice of `b`. The faces of the plane `2, 3` lie over the places `p` of the long sheet, `N 0 · N 1` of them over each. A sign `−1` on all faces over one place is a clog of the thinnest kind.

* `Zs σ`: the partition function with the signs `σ p` over the places. **`Zs_move`**, **`Zs_parity`**: a sign can be moved from place to place at no cost, by turning links to their negatives, so `Zs σ` depends on `σ` only through the parity of the number of clogs: it is `even` or `odd`.
* The flux string that runs along the block has the weight `even − odd`, and the block without it `even + odd` (on `(ℤ/L)⁴` these are the tree's `fluxZ` and `noFluxZ`, `RH.ToricCode.seam_levels`).
* **`string_is_parity`**: so the string's share is the mean of `(−1)` to the number of clogs, when the clogs come and go freely. Nothing else enters.
* **`coins`**: with the links held, the places are independent coins.
* **`string_area`**: hence the string's share is at most `tanh (β N₀ N₁)` to the number of places. **`string_cost`**: at most `exp (−A e^{−2β N₀ N₁})` for the area `A = N₂ N₃`: at every coupling the string costs at least `e^{−2β N₀ N₁}` for each unit of its area.

`ClogStringGrid.lean` has the tree's flux levels and the price of the string in a box with one unit of flux.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ClogString

open Real Finset MeasureTheory StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects

variable (N : Fin 4 → ℕ)

/-- The sites of the block. -/
abbrev Site : Type := ∀ i, ZMod (N i)

/-- A field on the block. -/
abbrev Conf : Type := Site N → Fin 4 → SUN 2

/-- The places of the long sheet. -/
abbrev Place : Type := ZMod (N 2) × ZMod (N 3)

variable {N}

/-- One step. -/
def go (x : Site N) (μ : Fin 4) : Site N := x + Pi.single μ 1

/-- The turn round a face. -/
def turn (U : Conf N) (x : Site N) (μ ν : Fin 4) : SUN 2 := U x μ * U (go x μ) ν * (U (go x ν) μ)⁻¹ * (U x ν)⁻¹

/-- The place under a site. -/
def under (x : Site N) : Place N := (x 2, x 3)

/-- A sign. -/
def sg (s : ZMod 2) : ℝ := (-1) ^ s.val

lemma sg_add (s t : ZMod 2) : sg (s + t) = sg s * sg t := by
  rcases zmod2_cases s with h | h <;> rcases zmod2_cases t with h' | h' <;> rw [h, h'] <;> simp [sg, val_one_two, show (1 + 1 : ZMod 2) = 0 by decide]
lemma sg_abs (s : ZMod 2) : |sg s| = 1 := by unfold sg; rw [abs_pow, abs_neg, abs_one, one_pow]
lemma sg_sq (s : ZMod 2) : sg s * sg s = 1 := by rw [← sg_add, CharTwo.add_self_eq_zero]; simp [sg]
lemma sg_zero : sg 0 = 1 := by simp [sg]
lemma sg_one : sg 1 = -1 := by simp [sg, val_one_two]

lemma c0_cs (s : ZMod 2) (P : SUN 2) : c0 (cs s * P) = sg s * c0 P := by
  rw [← RH.GlugRest.rtr_c0, ← RH.GlugRest.rtr_c0, rtr_cs_mul]; unfold sg; ring

lemma c0_abs (P : SUN 2) : |c0 P| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sum_sq P, sq_nonneg (c1 P), sq_nonneg (c2 P), sq_nonneg (c3 P), sq_nonneg (c0 P)]

variable [∀ i, NeZero (N i)]

/-- Haar measure on every link. -/
def haar (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : Measure (Conf N) := Measure.pi fun _ : Site N => Measure.pi fun _ : Fin 4 => sunHaar 2

instance : IsProbabilityMeasure (haar N) := by unfold haar; infer_instance

/-- The faces that are not in the long plane. -/
def rest (b : Site N → Fin 4 → Fin 4 → ZMod 2) (U : Conf N) : ℝ :=
  ∑ x : Site N, ∑ q ∈ univ.filter (fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧ q ≠ (2, 3)), sg (b x q.1 q.2) * c0 (turn U x q.1 q.2)

/-- The faces over one place of the long sheet. -/
def pile (b : Site N → Fin 4 → Fin 4 → ZMod 2) (U : Conf N) (p : Place N) : ℝ := ∑ x ∈ univ.filter (fun x : Site N => under x = p), sg (b x 2 3) * c0 (turn U x 2 3)

/-- The partition function with the sign `σ p` over every place `p`. -/
def Zs (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) (σ : Place N → ZMod 2) : ℝ := ∫ U, exp (β * (rest b U + ∑ p, sg (σ p) * pile b U p)) ∂haar N

/-! ## Signs move at no cost -/

/-- Links along `2` and `3` turned to their negatives, the same over each place. -/
def neg (f g : Place N → ZMod 2) (U : Conf N) : Conf N := fun x μ => (if μ = 2 then cs (f (under x)) else if μ = 3 then cs (g (under x)) else 1) * U x μ

lemma neg_pres (f g : Place N → ZMod 2) : MeasurePreserving (neg f g) (haar N) (haar N) :=
  measurePreserving_pi _ _ fun x => measurePreserving_pi _ _ fun μ => measurePreserving_mul_left (sunHaar 2) _

lemma under_go (x : Site N) (μ : Fin 4) : under (go x μ) = if μ = 2 then ((under x).1 + 1, (under x).2) else if μ = 3 then ((under x).1, (under x).2 + 1) else under x := by
  unfold under go
  fin_cases μ <;> simp

/-- How the signs change. -/
def bd (f g : Place N → ZMod 2) (p : Place N) : ZMod 2 := f p + g (p.1 + 1, p.2) + f (p.1, p.2 + 1) + g p

lemma c0_quad (s t u v : ZMod 2) (A B C D : SUN 2) : c0 (cs s * A * (cs t * B) * (cs u * C)⁻¹ * (cs v * D)⁻¹) = sg (s + t + u + v) * c0 (A * B * C⁻¹ * D⁻¹) := by
  rw [cs_mul_inv, cs_mul_inv, cs_mul_cs_mul, cs_mul_cs_mul, cs_mul_cs_mul, c0_cs]

lemma turn_neg_long (f g : Place N → ZMod 2) (U : Conf N) (x : Site N) : c0 (turn (neg f g U) x 2 3) = sg (bd f g (under x)) * c0 (turn U x 2 3) := by
  have h2 : under (go x 2) = ((under x).1 + 1, (under x).2) := by rw [under_go]; simp
  have h3 : under (go x 3) = ((under x).1, (under x).2 + 1) := by rw [under_go]; simp
  unfold turn neg bd
  simp only [if_true, show (3 : Fin 4) ≠ 2 by decide, if_false, h2, h3]
  exact c0_quad _ _ _ _ _ _ _ _

lemma turn_neg_rest (f g : Place N → ZMod 2) (U : Conf N) (x : Site N) {μ ν : Fin 4} (h : μ < ν) (hn : (μ, ν) ≠ (2, 3)) : c0 (turn (neg f g U) x μ ν) = c0 (turn U x μ ν) := by
  have hμ : μ ≠ 2 ∧ μ ≠ 3 := by revert μ ν; decide
  have hu : under (go x μ) = under x := by rw [under_go]; simp [hμ.1, hμ.2]
  unfold turn neg
  simp only [hμ.1, hμ.2, if_false, hu, one_mul]
  by_cases h2 : ν = 2
  · subst h2
    simp only [if_true]
    have := c0_quad 0 (f (under x)) 0 (f (under x)) (U x μ) (U (go x μ) 2) (U (go x 2) μ) (U x 2)
    simpa [cs_zero, CharTwo.add_self_eq_zero, sg_zero] using this
  · by_cases h3 : ν = 3
    · subst h3
      simp only [show (3 : Fin 4) ≠ 2 by decide, if_false, if_true]
      have := c0_quad 0 (g (under x)) 0 (g (under x)) (U x μ) (U (go x μ) 3) (U (go x 3) μ) (U x 3)
      simpa [cs_zero, CharTwo.add_self_eq_zero, sg_zero] using this
    · simp [h2, h3]

lemma rest_neg (b : Site N → Fin 4 → Fin 4 → ZMod 2) (f g : Place N → ZMod 2) (U : Conf N) : rest b (neg f g U) = rest b U := by
  unfold rest
  exact sum_congr rfl fun x _ => sum_congr rfl fun q hq => by rw [turn_neg_rest f g U x (mem_filter.1 hq).2.1 (mem_filter.1 hq).2.2]

lemma pile_neg (b : Site N → Fin 4 → Fin 4 → ZMod 2) (f g : Place N → ZMod 2) (U : Conf N) (p : Place N) : pile b (neg f g U) p = sg (bd f g p) * pile b U p := by
  unfold pile
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [turn_neg_long, (mem_filter.1 hx).2]; ring

theorem Zs_neg (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) (σ : Place N → ZMod 2) (f g : Place N → ZMod 2) : Zs β b (σ + bd f g) = Zs β b σ := by
  have e : ∀ U : Conf N, rest b U + ∑ p, sg ((σ + bd f g) p) * pile b U p = rest b (neg f g U) + ∑ p, sg (σ p) * pile b (neg f g U) p := fun U => by
    rw [rest_neg]
    refine congrArg (rest b U + ·) (sum_congr rfl fun p _ => ?_)
    rw [pile_neg, Pi.add_apply, sg_add, mul_assoc]
  unfold Zs
  simp only [e]
  have hm := (neg_pres (N := N) f g)
  have hme : MeasurableEmbedding (neg f g : Conf N → Conf N) := by
    have hinv : ∀ U : Conf N, neg f g (neg f g U) = U := fun U => by
      funext x μ
      unfold neg
      split_ifs <;> simp [← mul_assoc, cs_mul_self]
    exact (MeasurableEquiv.ofInvolutive (neg f g) hinv hm.measurable).measurableEmbedding
  exact hm.integral_comp hme (fun U => exp (β * (rest b U + ∑ p, sg (σ p) * pile b U p)))

/-- One clog, at the place `p`. -/
def at' (p : Place N) : Place N → ZMod 2 := Pi.single p 1

/-- **A clog moves at no cost.** -/
theorem Zs_move (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) (σ : Place N → ZMod 2) (p : Place N) : Zs β b (σ + at' p) = Zs β b (σ + at' 0) := by
  have s3 : ∀ (σ : Place N → ZMod 2) (i : ZMod (N 2)) (j : ZMod (N 3)), Zs β b (σ + at' (i, j + 1)) = Zs β b (σ + at' (i, j)) := fun σ i j => by
    have h : σ + at' (i, j + 1) = σ + at' (i, j) + bd (at' (i, j + 1)) 0 := by
      funext q
      have e : (at' (i, j + 1) : Place N → ZMod 2) (q.1, q.2 + 1) = at' (i, j) q := by
        unfold at'; simp only [Pi.single_apply, Prod.ext_iff, add_left_inj]
      simp only [Pi.add_apply, bd, Pi.zero_apply, add_zero, e]
      rw [add_assoc, add_comm (at' (i, j + 1) q), ← add_assoc (at' (i, j) q), CharTwo.add_self_eq_zero, zero_add]
    rw [h, Zs_neg]
  have s2 : ∀ (σ : Place N → ZMod 2) (i : ZMod (N 2)) (j : ZMod (N 3)), Zs β b (σ + at' (i + 1, j)) = Zs β b (σ + at' (i, j)) := fun σ i j => by
    have h : σ + at' (i + 1, j) = σ + at' (i, j) + bd 0 (at' (i + 1, j)) := by
      funext q
      have e : (at' (i + 1, j) : Place N → ZMod 2) (q.1 + 1, q.2) = at' (i, j) q := by
        unfold at'; simp only [Pi.single_apply, Prod.ext_iff, add_left_inj]
      simp only [Pi.add_apply, bd, Pi.zero_apply, zero_add, add_zero, e]
      rw [add_assoc, ← add_assoc (at' (i, j) q), CharTwo.add_self_eq_zero, zero_add]
    rw [h, Zs_neg]
  have t3 : ∀ (n : ℕ) (i : ZMod (N 2)), Zs β b (σ + at' (i, (n : ZMod (N 3)))) = Zs β b (σ + at' (i, 0)) := fun n i => by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, s3, ih]
  have t2 : ∀ n : ℕ, Zs β b (σ + at' ((n : ZMod (N 2)), 0)) = Zs β b (σ + at' 0) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero]; rfl
    | succ n ih => rw [Nat.cast_succ, s2, ih]
  obtain ⟨i, j⟩ := p
  have h1 := t3 j.val i
  have h2 := t2 i.val
  rw [ZMod.natCast_zmod_val] at h1 h2
  rw [h1, h2]

/-- The number of clogs, up to pairs. -/
def parity (σ : Place N → ZMod 2) : ZMod 2 := ∑ p, σ p

/-- No clog, or any even number. -/
def even (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) : ℝ := Zs β b 0

/-- One clog, or any odd number. -/
def odd (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) : ℝ := Zs β b (at' 0)

/-- **Only the parity of the number of clogs counts.** -/
theorem Zs_parity (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) (σ : Place N → ZMod 2) : Zs β b σ = if parity σ = 0 then even β b else odd β b := by
  classical
  have h : ∀ (S : Finset (Place N)) (τ : Place N → ZMod 2), Zs β b (τ + ∑ p ∈ S, at' p) = Zs β b (τ + S.card • at' 0) := fun S => by
    induction S using Finset.induction_on with
    | empty => intro τ; simp
    | insert p S hp ih =>
      intro τ
      rw [sum_insert hp, card_insert_of_notMem hp, ← add_assoc, ih (τ + at' p), add_right_comm, Zs_move, add_assoc, succ_nsmul]
  have e : σ = 0 + ∑ p ∈ univ.filter (fun p => σ p = 1), at' p := by
    funext q
    rw [zero_add, Finset.sum_apply, sum_congr rfl fun p _ => show (at' p : Place N → ZMod 2) q = if q = p then 1 else 0 from Pi.single_apply _ _ _, sum_ite_eq]
    rcases zmod2_cases (σ q) with h | h <;> simp [h]
  have c : ((univ.filter fun p => σ p = 1).card : ZMod 2) = parity σ := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun p _ => ?_
    rcases zmod2_cases (σ p) with h | h <;> simp [h]
  have k : ∀ n : ℕ, (n • at' 0 : Place N → ZMod 2) = (n : ZMod 2) • at' 0 := fun n => (Nat.cast_smul_eq_nsmul (ZMod 2) n _).symm
  rw [e, h, k, c, ← e, zero_add]
  rcases zmod2_cases (parity σ) with h | h <;> rw [h]
  · rw [zero_smul, if_pos rfl]; rfl
  · rw [one_smul, if_neg (by decide)]; rfl

/-! ## The string is the parity -/

lemma sum_parity (F : ZMod 2 → ℝ) : 2 * ∑ σ : Place N → ZMod 2, F (parity σ) = Fintype.card (Place N → ZMod 2) * (F 0 + F 1) := by
  classical
  have h : ∑ σ : Place N → ZMod 2, F (parity σ) = ∑ σ : Place N → ZMod 2, F (parity σ + 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (at' (0 : Place N)))]
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    show ∑ p, (σ p + (at' 0 : Place N → ZMod 2) p) = _
    rw [sum_add_distrib]
    congr 1
    unfold at'; rw [Finset.sum_pi_single']; simp
  rw [two_mul]
  nth_rewrite 2 [h]
  rw [← sum_add_distrib, sum_congr rfl fun σ _ => show F (parity σ) + F (parity σ + 1) = F 0 + F 1 from by
    rcases zmod2_cases (parity σ) with h | h <;> rw [h]
    · rw [zero_add]
    · rw [show (1 + 1 : ZMod 2) = 0 by decide, add_comm]]
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- The sum over all clogs, each with its sign. -/
theorem signed_sum (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) : 2 * ∑ σ, sg (parity σ) * Zs β b σ = Fintype.card (Place N → ZMod 2) * (even β b - odd β b) := by
  have := sum_parity (N := N) fun s => sg s * if s = 0 then even β b else odd β b
  simp only [← Zs_parity] at this
  rw [this, if_neg (by decide : ¬(1 : ZMod 2) = 0), sg_zero, sg_one]; simp; ring

/-- The sum over all clogs. -/
theorem free_sum (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) : 2 * ∑ σ, Zs β b σ = Fintype.card (Place N → ZMod 2) * (even β b + odd β b) := by
  have := sum_parity (N := N) fun s => if s = 0 then even β b else odd β b
  simp only [← Zs_parity] at this
  rw [this, if_neg (by decide : ¬(1 : ZMod 2) = 0)]; simp

/-- **The string's share is the mean of `(−1)` to the number of clogs.** -/
theorem string_is_parity (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) : (even β b - odd β b) / (even β b + odd β b) = (∑ σ, sg (parity σ) * Zs β b σ) / ∑ σ, Zs β b σ := by
  have h1 := signed_sum β b
  have h2 := free_sum β b
  have hc : (Fintype.card (Place N → ZMod 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← mul_div_mul_left _ (even β b + odd β b) hc, ← h1, ← h2, mul_div_mul_left _ _ two_ne_zero]

/-! ## The coins, and the area -/

lemma sum_two (g : ZMod 2 → ℝ) : ∑ s, g s = g 0 + g 1 := Fin.sum_univ_two g

lemma sum_signs (g : Place N → ZMod 2 → ℝ) : ∑ σ : Place N → ZMod 2, ∏ p, g p (σ p) = ∏ p, (g p 0 + g p 1) := by
  classical
  rw [← prod_congr rfl fun p _ => sum_two (g p), Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma sg_parity (σ : Place N → ZMod 2) : sg (parity σ) = ∏ p, sg (σ p) := by
  classical
  unfold parity
  induction (univ : Finset (Place N)) using Finset.induction_on with
  | empty => simp [sg_zero]
  | insert p S hp ih => rw [sum_insert hp, prod_insert hp, sg_add, ih]

lemma split_exp (β r : ℝ) (X : Place N → ℝ) (σ : Place N → ZMod 2) : exp (β * (r + ∑ p, sg (σ p) * X p)) = exp (β * r) * ∏ p, exp (β * (sg (σ p) * X p)) := by
  rw [mul_add, exp_add, mul_sum, exp_sum]

/-- **With the links held the places are independent coins**: the share of a pattern of clogs is a product over the places. -/
theorem coins (β : ℝ) (b : Site N → Fin 4 → Fin 4 → ZMod 2) (U : Conf N) (σ : Place N → ZMod 2) :
    exp (β * (rest b U + ∑ p, sg (σ p) * pile b U p)) / ∑ τ : Place N → ZMod 2, exp (β * (rest b U + ∑ p, sg (τ p) * pile b U p)) =
      ∏ p, exp (β * (sg (σ p) * pile b U p)) / (exp (β * pile b U p) + exp (-(β * pile b U p))) := by
  simp only [split_exp]
  rw [← mul_sum, sum_signs fun p s => exp (β * (sg s * pile b U p)), mul_div_mul_left _ _ (exp_pos _).ne', prod_div_distrib]
  simp [sg_zero, sg_one]

lemma continuous_turn (x : Site N) (μ ν : Fin 4) : Continuous fun U : Conf N => c0 (turn U x μ ν) := by
  have h : ∀ (y : Site N) (i : Fin 4), Continuous fun U : Conf N => U y i := fun y i => (continuous_apply i).comp (continuous_apply y)
  unfold turn
  exact continuous_c0.comp ((((h _ _).mul (h _ _)).mul (h _ _).inv).mul (h _ _).inv)

lemma continuous_rest (b : Site N → Fin 4 → Fin 4 → ZMod 2) : Continuous (rest b) := continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_turn x q.1 q.2)
lemma continuous_pile (b : Site N → Fin 4 → Fin 4 → ZMod 2) (p : Place N) : Continuous fun U => pile b U p := continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_turn x 2 3)

lemma int_conf {F : Conf N → ℝ} (hF : Continuous F) : Integrable F (haar N) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma pile_abs (b : Site N → Fin 4 → Fin 4 → ZMod 2) (U : Conf N) (p : Place N) : |pile b U p| ≤ N 0 * N 1 := by
  have hc : (univ.filter fun x : Site N => under x = p).card ≤ N 0 * N 1 := by
    have := card_le_card_of_injOn (s := univ.filter fun x : Site N => under x = p) (t := (univ : Finset (ZMod (N 0) × ZMod (N 1)))) (fun x => (x 0, x 1)) (fun _ _ => mem_univ _) (fun x hx y hy h => by
      have h1 : under x = under y := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
      obtain ⟨a0, a1⟩ := Prod.mk.inj h
      obtain ⟨a2, a3⟩ := Prod.mk.inj h1
      funext i
      fin_cases i <;> assumption)
    rwa [card_univ, Fintype.card_prod, ZMod.card, ZMod.card] at this
  calc |pile b U p| ≤ ∑ x ∈ univ.filter (fun x : Site N => under x = p), |sg (b x 2 3) * c0 (turn U x 2 3)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ univ.filter (fun x : Site N => under x = p), (1 : ℝ) := sum_le_sum fun x _ => by rw [abs_mul, sg_abs, one_mul]; exact c0_abs _
    _ ≤ N 0 * N 1 := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc

lemma coin_le {y c : ℝ} (h : |y| ≤ c) : |exp y - exp (-y)| ≤ tanh c * (exp y + exp (-y)) := by
  have hc : 0 < cosh c := cosh_pos c
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have a : 0 ≤ sinh (c - y) := sinh_nonneg_iff.2 (by linarith)
  have b : 0 ≤ sinh (c + y) := sinh_nonneg_iff.2 (by linarith)
  rw [sinh_sub] at a
  rw [sinh_add] at b
  have e1 : exp y - exp (-y) = 2 * sinh y := by rw [sinh_eq]; ring
  have e2 : exp y + exp (-y) = 2 * cosh y := by rw [cosh_eq]; ring
  rw [e1, e2, tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, le_div_iff₀ hc, abs_mul, abs_two]
  rcases abs_cases (sinh y) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith

/-- **The string's share falls with its area**, at every coupling: at most `tanh (β N₀ N₁)` for each place. -/
theorem string_area {β : ℝ} (hβ : 0 ≤ β) (b : Site N → Fin 4 → Fin 4 → ZMod 2) :
    |even β b - odd β b| ≤ tanh (β * (N 0 * N 1)) ^ (N 2 * N 3) * (even β b + odd β b) := by
  have hP : Fintype.card (Place N) = N 2 * N 3 := by rw [Fintype.card_prod, ZMod.card, ZMod.card]
  have hc : (0 : ℝ) < Fintype.card (Place N → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  have ci : ∀ σ : Place N → ZMod 2, Continuous fun U : Conf N => exp (β * (rest b U + ∑ p, sg (σ p) * pile b U p)) := fun σ =>
    continuous_exp.comp (continuous_const.mul ((continuous_rest b).add (continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_pile b p))))
  have s1 : ∑ σ, sg (parity σ) * Zs β b σ = ∫ U, exp (β * rest b U) * ∏ p, (exp (β * pile b U p) - exp (-(β * pile b U p))) ∂haar N := by
    unfold Zs
    simp only [← integral_const_mul]
    have cj : ∀ σ : Place N → ZMod 2, Continuous fun U : Conf N => sg (parity σ) * exp (β * (rest b U + ∑ p, sg (σ p) * pile b U p)) := fun σ => continuous_const.mul (ci σ)
    rw [← integral_finsetSum _ fun σ _ => int_conf (cj σ)]
    congr 1; funext U
    have := sum_signs (N := N) fun p s => sg s * exp (β * (sg s * pile b U p))
    simp only [sg_zero, sg_one, one_mul, neg_mul, mul_neg, ← sub_eq_add_neg] at this
    rw [← this, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [split_exp, sg_parity, prod_mul_distrib]; ring
  have s2 : ∑ σ, Zs β b σ = ∫ U, exp (β * rest b U) * ∏ p, (exp (β * pile b U p) + exp (-(β * pile b U p))) ∂haar N := by
    unfold Zs
    rw [← integral_finsetSum _ fun σ _ => int_conf (ci σ)]
    congr 1; funext U
    have := sum_signs (N := N) fun p s => exp (β * (sg s * pile b U p))
    simp only [sg_zero, sg_one, one_mul, neg_mul, mul_neg] at this
    rw [← this, mul_sum]
    exact sum_congr rfl fun σ _ => split_exp _ _ _ _
  have key : |∑ σ, sg (parity σ) * Zs β b σ| ≤ tanh (β * (N 0 * N 1)) ^ (N 2 * N 3) * ∑ σ, Zs β b σ := by
    rw [s1, s2, ← integral_const_mul]
    have cr : Continuous fun U : Conf N => exp (β * rest b U) := continuous_exp.comp (continuous_const.mul (continuous_rest b))
    have ce : ∀ p, Continuous fun U : Conf N => exp (β * pile b U p) := fun p => continuous_exp.comp (continuous_const.mul (continuous_pile b p))
    have cn : ∀ p, Continuous fun U : Conf N => exp (-(β * pile b U p)) := fun p => continuous_exp.comp (continuous_const.mul (continuous_pile b p)).neg
    refine (abs_integral_le_integral_abs).trans (integral_mono (int_conf ((cr.mul (continuous_finsetProd _ fun p _ => (ce p).sub (cn p))).abs))
      (int_conf (continuous_const.mul (cr.mul (continuous_finsetProd _ fun p _ => (ce p).add (cn p))))) fun U => ?_)
    show |exp (β * rest b U) * ∏ p, (exp (β * pile b U p) - exp (-(β * pile b U p)))| ≤ tanh (β * (N 0 * N 1)) ^ (N 2 * N 3) * (exp (β * rest b U) * ∏ p, (exp (β * pile b U p) + exp (-(β * pile b U p))))
    rw [abs_mul, abs_of_pos (exp_pos _), abs_prod, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    calc ∏ p, |exp (β * pile b U p) - exp (-(β * pile b U p))| ≤ ∏ p, tanh (β * (N 0 * N 1)) * (exp (β * pile b U p) + exp (-(β * pile b U p))) :=
          prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => coin_le (by rw [abs_mul, abs_of_nonneg hβ]; exact mul_le_mul_of_nonneg_left (pile_abs b U p) hβ)
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, hP]
  have h1 := signed_sum β b
  have h2 := free_sum β b
  have h3 : (Fintype.card (Place N → ZMod 2) : ℝ) * |even β b - odd β b| ≤ Fintype.card (Place N → ZMod 2) * (tanh (β * (N 0 * N 1)) ^ (N 2 * N 3) * (even β b + odd β b)) := by
    rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, ← h1, abs_mul, abs_two, mul_left_comm, ← h2]
    calc 2 * |∑ σ, sg (parity σ) * Zs β b σ| ≤ 2 * (tanh (β * (N 0 * N 1)) ^ (N 2 * N 3) * ∑ σ, Zs β b σ) := by linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hc

lemma tanh_cost {c : ℝ} (hc : 0 ≤ c) : 0 ≤ tanh c ∧ tanh c ≤ exp (-exp (-(2 * c))) := by
  have hC : 0 < cosh c := cosh_pos c
  have hu : exp (-(2 * c)) = exp (-c) * exp (-c) := by rw [← exp_add]; ring_nf
  have he : exp c * exp (-c) = 1 := by rw [← exp_add]; simp
  have hl : exp (-c) ≤ 1 := exp_le_one_iff.2 (by linarith)
  refine ⟨by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.2 hc) hC.le, ?_⟩
  have h1 : tanh c ≤ 1 - exp (-(2 * c)) := by
    rw [tanh_eq_sinh_div_cosh, div_le_iff₀ hC, sinh_eq, cosh_eq, hu]
    have hp := exp_pos (-c)
    nlinarith [mul_pos hp hp, mul_nonneg hp.le (sub_nonneg.2 hl), mul_nonneg (mul_pos hp hp).le (sub_nonneg.2 hl)]
  linarith [add_one_le_exp (-exp (-(2 * c)))]

/-- **At every coupling the string costs at least `e^{−2β N₀ N₁}` for each unit of its area.** -/
theorem string_cost {β : ℝ} (hβ : 0 ≤ β) (b : Site N → Fin 4 → Fin 4 → ZMod 2) :
    |even β b - odd β b| ≤ exp (-((N 2 * N 3 : ℕ) * exp (-(2 * (β * (N 0 * N 1)))))) * (even β b + odd β b) := by
  have hc : 0 ≤ β * ((N 0 : ℝ) * N 1) := by positivity
  obtain ⟨t0, t1⟩ := tanh_cost hc
  have hs : 0 ≤ even β b + odd β b := add_nonneg (integral_nonneg fun _ => (exp_pos _).le) (integral_nonneg fun _ => (exp_pos _).le)
  refine (string_area hβ b).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ t0 t1 _).trans (le_of_eq ?_)) hs)
  rw [← exp_nat_mul]; congr 1; ring

end RH.ClogString

end

#print axioms RH.ClogString.Zs_move
#print axioms RH.ClogString.Zs_parity
#print axioms RH.ClogString.string_is_parity
#print axioms RH.ClogString.coins
#print axioms RH.ClogString.string_area
#print axioms RH.ClogString.string_cost
