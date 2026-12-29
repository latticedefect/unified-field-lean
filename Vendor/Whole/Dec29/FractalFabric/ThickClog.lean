import Vendor.Whole.Dec29.FractalFabric.TileBlock

/-!
# The string costs in proportion to its area, at a price that does not grow with the thickness

Tom, 2026-12-29: "Use thick clogs / Try to prove the area cost with the π² clog, so the block can get thicker".

The block has the sides `l, l, 5l·n, 5l·m`, one unit of flux through the short sheet, and `SU(2)` at the coupling `β`.

* `low`: the block with no clog is not light: it has a flat field, and a ball round it.
* **`thick_area`**: for every thickness `l` there are `m₀ > 0` and `β₀` such that at every `β ≥ β₀`, and for a long sheet of any size, the string's share is at most `2 exp (−n m · m₀ e^{−461 β}/2)`. So the string costs in proportion to the number `n m` of tiles, its area over `25 l²`.
* **`thick_cost`**: the same in the area of the long sheet.
* **`area_of_clog`**: the price may be that of any clog one can show between walls at rest.

The number `461` is the same at every thickness. In `ClogString.string_cost` it is `2 l²`, the price of the thinnest clog.

**Not here**: `m₀` and `β₀` depend on `l`, and nothing is said of how. So the thickness can be any number, but the coupling has to be weak enough for it; this is not a string on `ℤ⁴` at a fixed coupling. The price `461` is a bound for one explicit field. Computed, that field costs about `102`, and the cheapest clog between walls at rest `6.67`, `9.07`, `9.47` at the thickness `2`, `3`, `4`, on the way to `π²` (`compute/thick_clog.py`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset MeasureTheory StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.ClogString RH.GlugRest RH.WeakCoupling RH.Clog

variable {l n m : ℕ} [NeZero l] [NeZero n] [NeZero m]

/-! ## The block at rest, and round it -/

lemma far_mul (X X' Y Y' : G) : far (X * Y) (X' * Y') ≤ far X X' + far Y Y' := by
  refine (far_tri _ (X' * Y) _).trans ?_
  rw [far_right, far_left]

lemma far_inv (X Y : G) : far X⁻¹ Y⁻¹ = far X Y := by
  unfold far
  rw [inv_inv, ← c0_inv (X⁻¹ * Y), mul_inv_rev, inv_inv, half_comm]

/-- The block at rest. -/
def still0 (e : Ln l n m) : G := if e.2 = 0 then E0 l (e.1 0, e.1 1) else if e.2 = 1 then E1 l (e.1 0, e.1 1) else 1

lemma loc_still (q : Ti n m) : loc (still0 (l := l) (n := n) (m := m)) q = std (E0 l) (E1 l) := by
  funext x i j μ
  unfold loc still0 std
  rfl

lemma std_rnd (p : ℕ × ℕ) {u v : Sh l → G} (h : Flat u v) (x : Sh l) (i j : ℕ) {μ ν : Fin 4} (hμ : μ < ν) : rnd (std u v) x i j μ ν = cs (bit p 0 x i j μ ν) := by
  have cs' : (μ = 0 ∧ ν = 1) ∨ (ν = 2) ∨ (ν = 3) := by revert μ ν; decide
  rcases cs' with ⟨rfl, rfl⟩ | rfl | rfl
  · have : bit p 0 x i j 0 1 = if x = (0, 0) then 1 else 0 := by unfold bit; simp
    rw [this, ← h x]; rfl
  · have : bit p 0 x i j μ 2 = 0 := by unfold bit; simp
    rw [this, cs_zero]; unfold rnd std sx; simp
  · have : bit p 0 x i j μ 3 = 0 := by unfold bit; simp
    rw [this, cs_zero]; unfold rnd std sx; simp

lemma fc_far (p : ℕ × ℕ) (σ : ZMod 2) (F : Fld l) (x : Sh l) (i j : ℕ) (μ ν : Fin 4) : fc p σ F x i j μ ν = far (rnd F x i j μ ν) (cs (bit p σ x i j μ ν)) ^ 2 / 2 := by
  rw [← cost_far]; unfold cost fc; rw [rtr_c0]; rfl

lemma near_face {δ : ℝ} (hδ : 0 ≤ δ) {U : Ln l n m → G} (hU : ∀ e, far (U e) (still0 e) < δ) (q : Ti n m) (x : Sh l) (i j : ℕ) {μ ν : Fin 4} (hμ : μ < ν) : fc (spot l) 0 (loc U q) x i j μ ν ≤ 8 * δ ^ 2 := by
  rw [fc_far, ← std_rnd (spot l) flat_end x i j hμ, ← loc_still (n := n) (m := m) q]
  have h : far (rnd (loc U q) x i j μ ν) (rnd (loc still0 q) x i j μ ν) ≤ 4 * δ := by
    unfold rnd
    refine (far_mul _ _ _ _).trans ?_
    refine (add_le_add ((far_mul _ _ _ _).trans (add_le_add (far_mul _ _ _ _) le_rfl)) le_rfl).trans ?_
    rw [far_inv, far_inv]
    have a : ∀ y i j μ, far (loc U q y i j μ) (loc still0 q y i j μ) ≤ δ := fun y i j μ => (hU _).le
    linarith [a x i j μ, a (sx μ x) (si μ i) (sj μ j) ν, a (sx ν x) (si ν i) (sj ν j) μ, a x i j ν]
  have h0 := far_nonneg (rnd (loc U q) x i j μ ν) (rnd (loc still0 q) x i j μ ν)
  nlinarith

lemma near_total {δ : ℝ} (hδ : 0 ≤ δ) {U : Ln l n m → G} (hU : ∀ e, far (U e) (still0 e) < δ) :
    wall U + ∑ q, sT (5 * l) l (spot l) 0 (U ∘ pull q) ≤ Fintype.card (Ti n m) * (1200 * (l : ℝ) ^ 4 * δ ^ 2) := by
  unfold wall
  rw [← sum_add_distrib]
  have h : ∀ q : Ti n m, (∑ x : Sh l, ∑ i ∈ range (5 * l), ∑ j ∈ range (5 * l), ∑ r ∈ pl.filter (fun r => ¬tf i j r), fc (spot l) 0 (loc U q) x i j r.1 r.2) + sT (5 * l) l (spot l) 0 (U ∘ pull q) ≤ 1200 * (l : ℝ) ^ 4 * δ ^ 2 := fun q => by
    rw [act_emb]
    unfold act
    rw [← sum_add_distrib]
    calc _ ≤ ∑ _x : Sh l, ∑ _i ∈ range (5 * l), ∑ _j ∈ range (5 * l), ∑ _r ∈ pl, 8 * δ ^ 2 := by
          refine sum_le_sum fun x _ => ?_
          rw [← sum_add_distrib]
          refine sum_le_sum fun i _ => ?_
          rw [← sum_add_distrib]
          refine sum_le_sum fun j _ => ?_
          rw [add_comm, sum_filter_add_sum_filter_not]
          exact sum_le_sum fun r hr => near_face hδ hU q x i j (mem_filter.1 hr).2
      _ = _ := by
          simp only [sum_const, card_univ, card_range, nsmul_eq_mul]
          rw [show pl.card = 6 by decide, Fintype.card_prod, ZMod.card]; push_cast; ring
  refine (sum_le_sum fun q _ => h q).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

lemma continuous_far1 : Continuous fun g : G => far g 1 := by
  unfold far
  exact (continuous_const.sub (continuous_const.mul (continuous_c0.comp (continuous_id.mul continuous_const)))).sqrt

/-- The size of a ball. -/
def ball (δ : ℝ) : ℝ := (sunHaar 2).real {g : G | far g 1 < δ}

lemma ball_pos {δ : ℝ} (hδ : 0 < δ) : 0 < ball δ := by
  have : (sunHaar 2).IsOpenPosMeasure := by unfold sunHaar; infer_instance
  have ho : IsOpen {g : G | far g 1 < δ} := isOpen_lt continuous_far1 continuous_const
  unfold ball
  rw [measureReal_def]
  exact ENNReal.toReal_pos (ho.measure_pos _ ⟨1, by show far 1 1 < δ; rw [far_self]; exact hδ⟩).ne' (measure_ne_top _ _)

lemma ball_at (δ : ℝ) (a : G) : sunHaar 2 {g : G | far g a < δ} = sunHaar 2 {g : G | far g 1 < δ} := by
  have hm := measurePreserving_mul_right (sunHaar 2) a⁻¹
  have e : {g : G | far g a < δ} = (fun g => g * a⁻¹) ⁻¹' {g : G | far g 1 < δ} := by
    ext g
    show far g a < δ ↔ far (g * a⁻¹) 1 < δ
    rw [← far_right a⁻¹ g a, mul_inv_cancel]
  rw [e, hm.measure_preimage (isOpen_lt continuous_far1 continuous_const).measurableSet.nullMeasurableSet]

lemma card_links : Fintype.card (Ln l n m) = 100 * l ^ 4 * Fintype.card (Ti n m) := by
  have h := site_sum (l := l) (n := n) (m := m) fun _ => (1 : ℝ)
  simp only [sum_const, card_univ, card_range, nsmul_eq_mul, mul_one] at h
  have h2 : Fintype.card (Site (sides l n m)) = Fintype.card (Ti n m) * (Fintype.card (Sh l) * (5 * l * (5 * l))) := by exact_mod_cast h
  rw [Fintype.card_prod, h2, Fintype.card_fin, Fintype.card_prod (ZMod l), ZMod.card]; ring

lemma continuous_loc (q : Ti n m) (x : Sh l) (i j : ℕ) (μ : Fin 4) : Continuous fun U : Ln l n m → G => loc U q x i j μ := continuous_apply (mk x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j), μ)

lemma continuous_wall : Continuous fun U : Ln l n m → G => wall U := by
  unfold wall fc rnd
  refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun r _ => ?_
  have h := continuous_loc (l := l) (n := n) (m := m) q
  exact continuous_const.sub (continuous_const.mul (continuous_c0.comp ((((h x i j r.1).mul (h _ _ _ r.2)).mul (h _ _ _ r.1).inv).mul (h x i j r.2).inv)))

/-- A mean over a part is at most the mean. -/
lemma part_le {E : Type} [Fintype E] {D : Set (E → G)} (hD : MeasurableSet D) {F : (E → G) → ℝ} (cF : Continuous F) (F0 : ∀ U, 0 ≤ F U) {a : ℝ} (h : ∀ U ∈ D, a ≤ F U) : (hM E).real D * a ≤ ∫ U, F U ∂hM E := by
  have i1 : IntegrableOn (fun _ : E → G => a) D (hM E) := (integrable_const a).integrableOn
  have i2 : IntegrableOn F D (hM E) := (int_hM cF).integrableOn
  calc (hM E).real D * a = ∫ _ in D, a ∂hM E := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ U in D, F U ∂hM E := setIntegral_mono_on i1 i2 hD h
    _ ≤ _ := setIntegral_le_integral (int_hM cF) (Filter.Eventually.of_forall F0)

/-- **The block with no clog is not light.** -/
theorem low {η : ℝ} (hη : 0 < η) : ∃ v : ℝ, 0 < v ∧ ∀ (n m : ℕ) [NeZero n] [NeZero m] (β : ℝ), 0 ≤ β →
    (v * exp (-(β * η / 16))) ^ Fintype.card (Ti n m) ≤ ∫ U, exp (-(β * wall U)) * ∏ q : Ti n m, exp (-(β * sT (5 * l) l (spot l) 0 (U ∘ pull q))) ∂hM (Ln l n m) := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  set δ := √(η / (19200 * (l : ℝ) ^ 4)) with hδ
  have hδ0 : 0 < δ := sqrt_pos.2 (by positivity)
  have hδ2 : 1200 * (l : ℝ) ^ 4 * δ ^ 2 = η / 16 := by rw [hδ, sq_sqrt (by positivity)]; field_simp; norm_num
  refine ⟨ball δ ^ (100 * l ^ 4), pow_pos (ball_pos hδ0) _, fun n m _ _ β hβ => ?_⟩
  set D : Set (Ln l n m → G) := Set.pi Set.univ fun e => {g : G | far g (still0 e) < δ} with hD
  have hDm : MeasurableSet D := MeasurableSet.univ_pi fun e => by
    have : {g : G | far g (still0 e) < δ} = (fun g => g * (still0 e)⁻¹) ⁻¹' {g : G | far g 1 < δ} := by
      ext g
      show far g (still0 e) < δ ↔ far (g * (still0 e)⁻¹) 1 < δ
      rw [← far_right (still0 e)⁻¹ g (still0 e), mul_inv_cancel]
    rw [this]
    exact (isOpen_lt continuous_far1 continuous_const).measurableSet.preimage (measurable_mul_const _)
  have hDv : (hM (Ln l n m)).real D = (ball δ ^ (100 * l ^ 4)) ^ Fintype.card (Ti n m) := by
    rw [measureReal_def, hD, Measure.pi_pi, prod_congr rfl fun e _ => ball_at δ (still0 e), prod_const, card_univ, ENNReal.toReal_pow, card_links, pow_mul]; rfl
  have cw : Continuous fun U : Ln l n m → G => wall U := continuous_wall
  have cp : ∀ q : Ti n m, Continuous fun U : Ln l n m → G => U ∘ pull q := fun q => continuous_pi fun a => continuous_apply (pull q a)
  have cF : Continuous fun U : Ln l n m → G => exp (-(β * wall U)) * ∏ q : Ti n m, exp (-(β * sT (5 * l) l (spot l) 0 (U ∘ pull q))) :=
    (continuous_exp.comp (continuous_const.mul cw).neg).mul (continuous_finsetProd _ fun q _ => continuous_exp.comp (continuous_const.mul ((continuous_sT _ _ _).comp (cp q))).neg)
  have hp := part_le hDm cF (fun U => mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => (exp_pos _).le)) (a := exp (-(β * (Fintype.card (Ti n m) * (η / 16))))) fun U hU => by
    have h := near_total hδ0.le (U := U) fun e => hU e (Set.mem_univ e)
    rw [hδ2] at h
    rw [← exp_sum, ← exp_add]
    refine exp_le_exp.2 ?_
    rw [sum_neg_distrib, ← mul_sum]
    have := mul_le_mul_of_nonneg_left h hβ
    linarith
  refine le_trans (le_of_eq ?_) hp
  rw [hDv, mul_pow, ← exp_nat_mul]; congr 2; ring

/-! ## The sum over the clogs of the tiles -/

section signs

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma q_signs (g : Q → ZMod 2 → ℝ) : ∑ s : Q → ZMod 2, ∏ q, g q (s q) = ∏ q, (g q 0 + g q 1) := by
  rw [← prod_congr rfl fun q _ => sum_two (g q), Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma q_sg (s : Q → ZMod 2) : sg (∑ q, s q) = ∏ q, sg (s q) := by
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => simp [sg_zero]
  | insert p S hp ih => rw [sum_insert hp, prod_insert hp, sg_add, ih]

lemma q_parity (q₀ : Q) (F : ZMod 2 → ℝ) : 2 * ∑ s : Q → ZMod 2, F (∑ q, s q) = Fintype.card (Q → ZMod 2) * (F 0 + F 1) := by
  have h : ∑ s : Q → ZMod 2, F (∑ q, s q) = ∑ s : Q → ZMod 2, F (∑ q, s q + 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single q₀ (1 : ZMod 2) : Q → ZMod 2))]
    refine sum_congr rfl fun s _ => ?_
    congr 1
    show ∑ q, (s q + (Pi.single q₀ (1 : ZMod 2) : Q → ZMod 2) q) = _
    rw [sum_add_distrib, Finset.sum_pi_single']; simp
  rw [two_mul]
  nth_rewrite 2 [h]
  rw [← sum_add_distrib, sum_congr rfl fun s _ => show F (∑ q, s q) + F (∑ q, s q + 1) = F 0 + F 1 from by
    rcases zmod2_cases (∑ q, s q) with h | h <;> rw [h]
    · rw [zero_add]
    · rw [show (1 + 1 : ZMod 2) = 0 by decide, add_comm]]
  rw [sum_const, card_univ, nsmul_eq_mul]

end signs

lemma ext_parity (s : Ti n m → ZMod 2) : parity (ext (l := l) s) = ∑ q, s q := by
  unfold parity ext
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum]
  unfold at'
  rw [Finset.sum_pi_single']; simp

/-- The block with the clogs `s`, on its links. -/
lemma Zs_tiles (β : ℝ) (s : Ti n m → ZMod 2) : Zs β (unit1 (l := l) (n := n) (m := m)) (ext s) = exp (6 * Fintype.card (Site (sides l n m)) * β) * ∫ U, exp (-(β * wall U)) * ∏ q : Ti n m, exp (-(β * sT (5 * l) l (spot l) (s q) (U ∘ pull q))) ∂hM (Ln l n m) := by
  have hm := RH.TransferOperator.measurePreserving_curry (ι := Site (sides l n m)) (κ := Fin 4) (sunHaar 2)
  have h1 : Zs β (unit1 (l := l) (n := n) (m := m)) (ext s) = ∫ U : Ln l n m → G, exp (β * (rest unit1 (fun y μ => U (y, μ)) + ∑ p, sg (ext (l := l) s p) * pile unit1 (fun y μ => U (y, μ)) p)) ∂hM (Ln l n m) :=
    (hm.integral_comp' (f := MeasurableEquiv.curry (Site (sides l n m)) (Fin 4) (SUN 2)) fun U => exp (β * (rest unit1 U + ∑ p, sg (ext (l := l) s p) * pile unit1 U p))).symm
  rw [h1, ← integral_const_mul]
  congr 1; funext U
  rw [split, ← exp_sum, ← exp_add, ← exp_add]
  congr 1
  rw [sum_neg_distrib, ← mul_sum]; ring

/-! ## The string -/

/-- The block with no clog, or any even number. -/
def evenT (l n m : ℕ) [NeZero l] [NeZero n] [NeZero m] (β : ℝ) : ℝ := even β (unit1 (l := l) (n := n) (m := m))

/-- The block with one clog, or any odd number. -/
def oddT (l n m : ℕ) [NeZero l] [NeZero n] [NeZero m] (β : ℝ) : ℝ := odd β (unit1 (l := l) (n := n) (m := m))

/-- **The price of any clog will do**: if a tile at rest can be given either sign for less than `P`, the string costs in proportion to its area at the price `P`. -/
theorem area_of_pays {l : ℕ} [NeZero l] {P : ℝ} (hP : 0 < P) (hpay : Pays (isIn (b := 5 * l) (l := l)) (sT (5 * l) l (spot l)) P) : ∃ m₀ β₀ : ℝ, 0 < m₀ ∧ 0 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (n m : ℕ) [NeZero n] [NeZero m],
    |evenT l n m β - oddT l n m β| ≤ 2 * exp (-(m₀ * exp (-(P * β)) * (n * m : ℕ) / 2)) * (evenT l n m β + oddT l n m β) := by
  have hs : ∀ σ, Continuous (sT (5 * l) l (spot l) σ) := fun σ => continuous_sT _ _ _
  have h0 : ∀ σ V, 0 ≤ sT (5 * l) l (spot l) σ V := fun σ V => act_nonneg _ _ _ _
  obtain ⟨η, m₁, hη, hm₁, hgood⟩ := compact_pay hs h0 hP hpay
  obtain ⟨v, hv, hlow⟩ := low (l := l) hη
  refine ⟨min m₁ 1, max (4 / η) (max (16 / η * log (2 / v)) 0), lt_min hm₁ one_pos, le_max_of_le_right (le_max_right _ _), fun β hβ n m _ _ => ?_⟩
  have b1 : 4 / η ≤ β := (le_max_left _ _).trans hβ
  have b2 : 16 / η * log (2 / v) ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have b0 : 0 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  set κ := min m₁ 1 * exp (-(P * β)) with hκ
  have e1 : exp (-(P * β)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hP.le b0))
  have κ0 : 0 < κ := mul_pos (lt_min hm₁ one_pos) (exp_pos _)
  have κ1 : κ ≤ 1 := mul_le_one₀ (min_le_right _ _) (exp_pos _).le e1
  have κη : κ ≤ β * η / 4 := by
    refine κ1.trans ?_
    rw [div_le_iff₀ hη] at b1
    linarith
  have hv2 : 2 ≤ v * exp (β * η / 16) := by
    have : log (2 / v) ≤ β * η / 16 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hη] at b2; linarith
    have h3 := (log_le_iff_le_exp (by positivity)).1 this
    rw [div_le_iff₀ hv] at h3; linarith
  have good : ∀ V : Lk (5 * l) l → G, (∃ σ, sT (5 * l) l (spot l) σ V < η) → ∀ σ, κ ≤ wt isIn (sT (5 * l) l (spot l)) β σ V := fun V hV σ =>
    (mul_le_mul_of_nonneg_right (min_le_left m₁ 1) (exp_pos _).le).trans (hgood β b0 V hV σ)
  have cw : Continuous fun U : Ln l n m → G => wall U := continuous_wall
  have w0 : ∀ U : Ln l n m → G, 0 ≤ wall U := fun U => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => fc_nonneg _ _ _ _ _ _ _ _
  have main := tiles_le (own (l := l) (n := n) (m := m)) hs h0 cw w0 (fun q U c => wall_redo q U c) b0 κ0 κ1 κη hv2 good (hlow n m β b0)
  -- the two sums over the clogs
  have cp : ∀ q : Ti n m, Continuous fun U : Ln l n m → G => U ∘ pull q := fun q => continuous_pi fun a => continuous_apply (pull q a)
  have cF : ∀ s : Ti n m → ZMod 2, Continuous fun U : Ln l n m → G => exp (-(β * wall U)) * ∏ q : Ti n m, exp (-(β * sT (5 * l) l (spot l) (s q) (U ∘ pull q))) := fun s =>
    (continuous_exp.comp (continuous_const.mul cw).neg).mul (continuous_finsetProd _ fun q _ => continuous_exp.comp (continuous_const.mul ((hs _).comp (cp q))).neg)
  set c := exp (6 * Fintype.card (Site (sides l n m)) * β) with hc
  have q₀ : Ti n m := (⟨0, NeZero.pos n⟩, ⟨0, NeZero.pos m⟩)
  have sD : ∑ s : Ti n m → ZMod 2, sg (∑ q, s q) * Zs β (unit1 (l := l)) (ext s) = c * ∫ U, exp (-(β * wall U)) * ∏ q : Ti n m, (exp (-(β * sT (5 * l) l (spot l) 0 (U ∘ pull q))) - exp (-(β * sT (5 * l) l (spot l) 1 (U ∘ pull q)))) ∂hM (Ln l n m) := by
    simp only [Zs_tiles]
    have e : ∀ s : Ti n m → ZMod 2, sg (∑ q, s q) * (c * ∫ U, exp (-(β * wall U)) * ∏ q : Ti n m, exp (-(β * sT (5 * l) l (spot l) (s q) (U ∘ pull q))) ∂hM (Ln l n m)) =
        c * ∫ U, sg (∑ q, s q) * (exp (-(β * wall U)) * ∏ q : Ti n m, exp (-(β * sT (5 * l) l (spot l) (s q) (U ∘ pull q)))) ∂hM (Ln l n m) := fun s => by rw [integral_const_mul]; ring
    rw [sum_congr rfl fun s _ => e s, ← mul_sum]
    have cG : ∀ s : Ti n m → ZMod 2, Continuous fun U : Ln l n m → G => sg (∑ q, s q) * (exp (-(β * wall U)) * ∏ q : Ti n m, exp (-(β * sT (5 * l) l (spot l) (s q) (U ∘ pull q)))) := fun s => continuous_const.mul (cF s)
    rw [← integral_finsetSum _ fun s _ => int_hM (cG s)]
    congr 2; funext U
    have := q_signs fun (q : Ti n m) σ => sg σ * exp (-(β * sT (5 * l) l (spot l) σ (U ∘ pull q)))
    simp only [sg_zero, sg_one, one_mul, neg_mul, ← sub_eq_add_neg] at this
    rw [← this, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [q_sg, prod_mul_distrib]; ring
  have sT' : ∑ s : Ti n m → ZMod 2, Zs β (unit1 (l := l)) (ext s) = c * ∫ U, exp (-(β * wall U)) * ∏ q : Ti n m, (exp (-(β * sT (5 * l) l (spot l) 0 (U ∘ pull q))) + exp (-(β * sT (5 * l) l (spot l) 1 (U ∘ pull q)))) ∂hM (Ln l n m) := by
    simp only [Zs_tiles]
    rw [← mul_sum, ← integral_finsetSum _ fun s _ => int_hM (cF s)]
    congr 2; funext U
    rw [← q_signs fun (q : Ti n m) σ => exp (-(β * sT (5 * l) l (spot l) σ (U ∘ pull q))), mul_sum]
  have pD := q_parity q₀ fun t => sg t * if t = 0 then evenT l n m β else oddT l n m β
  have pT := q_parity q₀ fun t => if t = 0 then evenT l n m β else oddT l n m β
  have zp : ∀ s : Ti n m → ZMod 2, (if ∑ q, s q = 0 then evenT l n m β else oddT l n m β) = Zs β (unit1 (l := l) (n := n) (m := m)) (ext s) := fun s => by rw [Zs_parity, ext_parity]; rfl
  simp only [zp] at pD pT
  rw [sD, if_neg (by decide : ¬(1 : ZMod 2) = 0), sg_zero, sg_one] at pD
  rw [sT', if_neg (by decide : ¬(1 : ZMod 2) = 0)] at pT
  simp only [if_true] at pD pT
  have hc0 : 0 < c := exp_pos _
  have hN : (0 : ℝ) < Fintype.card (Ti n m → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  have cardT : Fintype.card (Ti n m) = n * m := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [cardT] at main
  set A := ∫ U, exp (-(β * wall U)) * ∏ q : Ti n m, (exp (-(β * sT (5 * l) l (spot l) 0 (U ∘ pull q))) - exp (-(β * sT (5 * l) l (spot l) 1 (U ∘ pull q)))) ∂hM (Ln l n m)
  set B := ∫ U, exp (-(β * wall U)) * ∏ q : Ti n m, (exp (-(β * sT (5 * l) l (spot l) 0 (U ∘ pull q))) + exp (-(β * sT (5 * l) l (spot l) 1 (U ∘ pull q)))) ∂hM (Ln l n m)
  set M : ℝ := ((Fintype.card (Ti n m → ZMod 2) : ℕ) : ℝ)
  set a := evenT l n m β
  set o := oddT l n m β
  have k1 : M * |a - o| = 2 * c * |A| := by
    rw [← abs_of_pos hN, ← abs_mul]
    have : M * (a - o) = 2 * c * A := by linarith
    rw [this, abs_mul, abs_of_pos (by positivity)]
  have k2 : M * (a + o) = 2 * c * B := by linarith
  refine le_of_mul_le_mul_left ?_ hN
  rw [k1]
  calc 2 * c * |A| ≤ 2 * c * (2 * exp (-(κ * (n * m : ℕ) / 2)) * B) := mul_le_mul_of_nonneg_left main (by positivity)
    _ = 2 * exp (-(κ * (n * m : ℕ) / 2)) * (M * (a + o)) := by rw [k2]; ring
    _ = _ := by ring

/-- **The string costs in proportion to its area, at a price that does not grow with the thickness.** -/
theorem thick_area (l : ℕ) [NeZero l] : ∃ m₀ β₀ : ℝ, 0 < m₀ ∧ 0 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (n m : ℕ) [NeZero n] [NeZero m],
    |evenT l n m β - oddT l n m β| ≤ 2 * exp (-(m₀ * exp (-(461 * β)) * (n * m : ℕ) / 2)) * (evenT l n m β + oddT l n m β) := area_of_pays (by norm_num) tile_pays

/-- **Any clog between walls at rest sets a price**: a field that is the standard sheet at the walls, with one clog, for less than `P`. -/
theorem area_of_clog {l : ℕ} [NeZero l] {P : ℝ} {F : Fld l} (hw : ∀ x i j μ, used (5 * l) i j μ → ¬inn (5 * l) i j μ → F x i j μ = std (E0 l) (E1 l) x i j μ) (hF : act (5 * l) (spot l) 1 F < P) :
    ∃ m₀ β₀ : ℝ, 0 < m₀ ∧ 0 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (n m : ℕ) [NeZero n] [NeZero m],
      |evenT l n m β - oddT l n m β| ≤ 2 * exp (-(m₀ * exp (-(P * β)) * (n * m : ℕ) / 2)) * (evenT l n m β + oddT l n m β) :=
  area_of_pays ((act_nonneg _ _ _ _).trans_lt hF) (pays_of hw hF)

/-- **In the area of the long sheet**: at every thickness the cost for each unit of area is at least a fixed number times `e^{−461 β}`. -/
theorem thick_cost (l : ℕ) [NeZero l] : ∃ c₀ β₀ : ℝ, 0 < c₀ ∧ 0 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (n m : ℕ) [NeZero n] [NeZero m],
    |evenT l n m β - oddT l n m β| ≤ 2 * exp (-(c₀ * exp (-(461 * β)) * ((5 * l * n : ℕ) * (5 * l * m : ℕ)))) * (evenT l n m β + oddT l n m β) := by
  obtain ⟨m₀, β₀, h1, h2, h3⟩ := thick_area l
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  refine ⟨m₀ / (50 * (l : ℝ) ^ 2), β₀, by positivity, h2, fun β hβ n m _ _ => (h3 β hβ n m).trans (le_of_eq ?_)⟩
  congr 3
  push_cast; field_simp; ring

end RH.ThickClog

end

#print axioms RH.ThickClog.low
#print axioms RH.ThickClog.area_of_pays
#print axioms RH.ThickClog.area_of_clog
#print axioms RH.ThickClog.thick_area
#print axioms RH.ThickClog.thick_cost
