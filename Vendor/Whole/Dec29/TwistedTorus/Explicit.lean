import Vendor.Whole.Dec29.TwistedTorus.Expand

/-!
# The twisted box at weak coupling, with a rate that is a power of the side

Tom, 2026-12-29: "Make β₀(l) explicit, so the steps reach an l that grows with β".

* `ave_eq`: the average over the constant gauge transformations and the four flips, exactly.
* `between`: at one `β`, two inequalities between the box and the integral of `fh`, with an error `e^{−βs}`.
* **`box_rate`**: for each `ε` there is one `K` such that for every box with sides at most `m` and every `β ≥ K m³³` the scaled box is within the factor `ε` of its limit, and the box with a second unit of flux is below `ε` times
  that limit.

`K` is a number that does not depend on the box. It comes from compactness on the lattice of one site (`OneSite.lean`) and is not computed. The power `33` is what this proof gives, not what is true.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 MeasureTheory Filter Topology RH.TransferOperator RH.OneBox RH.ToricCode
open scoped Quaternion

variable {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l]

/-! ## Constant gauge transformations and flips, in the tree gauge -/

/-- A constant gauge transformation. -/
def cg (γ : X₁ → SUN 2) (u : Lk (BX t a l)) : Lk (BX t a l) := (bg t a l).gact (fun _ => γ (0, 0, 0, 0)) u

theorem cut_cg (γ : X₁ → SUN 2) (u : Lk (BX t a l)) : cut (cg γ u) = cg γ (cut u) := by
  funext x μ
  by_cases h : tr x μ
  · rw [cut_tree h]
    show (1 : SUN 2) = γ (0, 0, 0, 0) * cut u x μ * ((bg t a l).T μ (fun _ => γ (0, 0, 0, 0)) x)⁻¹
    rw [cut_tree h, T_off _ h.1, mul_one, mul_inv_cancel]
  · rw [cut_free h]
    show γ (0, 0, 0, 0) * u x μ * _ = γ (0, 0, 0, 0) * cut u x μ * _
    rw [cut_free h]

theorem hub_cg (γ : X₁ → SUN 2) (u : Lk (BX t a l)) : hub (cg γ u) = B₁.gact γ (hub u) := by
  funext x μ
  have hs : ∀ y : X₁, y = (0, 0, 0, 0) := fun y => Subsingleton.elim _ _
  show γ (0, 0, 0, 0) * u (bs μ) μ * (bW μ (bs μ) * γ (0, 0, 0, 0) * (bW μ (bs μ))⁻¹)⁻¹ = γ x * u (bs μ) μ * (bW μ x * γ (shf 1 1 1 μ x) * (bW μ x)⁻¹)⁻¹
  rw [bW_on (wall_bs μ), bW_on (wall₁ μ x), hs x, hs (shf 1 1 1 μ (0, 0, 0, 0))]

omit [NeZero t] [NeZero a] [NeZero l] in
theorem cW_off (e : Bool × Bool) {x : BX t a l} {μ : Fin 4} (h : ¬ wall μ x) : cW e x μ = 1 := if_neg (by
  rintro (⟨rfl, -, h1⟩ | ⟨rfl, -, h1⟩) <;> exact h h1)

theorem cut_flip (e : Bool × Bool) (u : Lk (BX t a l)) : cut (Bg.flip (cW e) u) = Bg.flip (cW e) (cut u) := by
  funext x μ
  show (if tr x μ then 1 else cW e x μ * u x μ) = cW e x μ * (if tr x μ then 1 else u x μ)
  split_ifs with h
  · rw [cW_off e h.1, one_mul]
  · rfl

theorem hub_flip (e : Bool × Bool) (u : Lk (BX t a l)) : hub (Bg.flip (cW e) u) = Bg.flip (cW e) (hub u) := by
  funext x μ
  show cW e (bs μ) μ * u (bs μ) μ = cW e x μ * u (bs μ) μ
  congr 1
  unfold cW
  refine if_congr (or_congr ?_ ?_) rfl rfl
  · constructor <;> rintro ⟨rfl, h, -⟩
    · exact ⟨rfl, h, wall₁ 0 x⟩
    · exact ⟨rfl, h, wall_bs 0⟩
  · constructor <;> rintro ⟨rfl, h, -⟩
    · exact ⟨rfl, h, wall₁ 1 x⟩
    · exact ⟨rfl, h, wall_bs 1⟩

/-! ## The average, exactly -/

/-- The integral with the holonomies fixed. -/
def I0 (t a l : ℕ) [NeZero t] [NeZero a] [NeZero l] (β : ℝ) : ℝ := ∫ u, exp (-(β * ((bg t a l).act (cut u) + G₁ (hub (cut u))))) ∂lkHaar (BX t a l)

theorem continuous_cutAct : Continuous fun u : Lk (BX t a l) => (bg t a l).act (cut u) := (bg t a l).continuous_act.comp continuous_cut
theorem continuous_cutG : Continuous fun u : Lk (BX t a l) => G₁ (hub (cut u)) := continuous_G₁.comp (continuous_hub.comp continuous_cut)

theorem gfix_cg (β : ℝ) (u : Lk (BX t a l)) : gfix (siteHaar X₁) cg (fun u => G₁ (hub (cut u))) β u = gfix (siteHaar X₁) B₁.gact G₁ β (hub (cut u)) := by
  unfold gfix
  simp only [cut_cg, hub_cg]

theorem continuous_cg : Continuous fun p : (X₁ → SUN 2) × Lk (BX t a l) => cg p.1 p.2 := by unfold cg Bg.gact Bg.T; fun_prop

theorem act_cut_cg (γ : X₁ → SUN 2) (u : Lk (BX t a l)) : (bg t a l).act (cut (cg γ u)) = (bg t a l).act (cut u) := by rw [cut_cg]; exact (bg t a l).act_gact _ _

theorem one_flip (β : ℝ) (e : Bool × Bool) : Integrable (fun u => exp (-(β * (bg t a l).act (cut u))) * gfix (siteHaar X₁) B₁.gact G₁ β (Bg.flip (cW e) (hub (cut u)))) (lkHaar (BX t a l)) ∧
    ∫ u, exp (-(β * (bg t a l).act (cut u))) * gfix (siteHaar X₁) B₁.gact G₁ β (Bg.flip (cW e) (hub (cut u))) ∂lkHaar (BX t a l) = I0 t a l β := by
  set H := lkHaar (BX t a l)
  have hfl : ∀ u : Lk (BX t a l), Bg.flip (cW e) (hub (cut u)) = hub (cut (Bg.flip (cW e) u)) := fun u => by rw [cut_flip, hub_flip]
  have hS : ∀ u : Lk (BX t a l), (bg t a l).act (cut (Bg.flip (cW e) u)) = (bg t a l).act (cut u) := fun u => by rw [cut_flip]; exact Bg.act_flip (sgn_cW e) _
  have hm := Bg.mp_flip (cW (t := t) (a := a) (l := l) e)
  have hfix := fix_eq (μ := H) (ν := siteHaar X₁) (act := cg) (continuous_cutAct (t := t) (a := a) (l := l)) continuous_cutG continuous_cg (fun γ => (bg t a l).mp_gact _) act_cut_cg β
  have hi0 : Integrable (fun u => exp (-(β * (bg t a l).act (cut u))) * gfix (siteHaar X₁) cg (fun u => G₁ (hub (cut u))) β u) H := by
    have h := (integrable_weight (μ := H) (ν := siteHaar X₁) (act := cg) (continuous_cutAct (t := t) (a := a) (l := l)) continuous_cutG continuous_cg β).integral_prod_left
    refine h.congr (Eventually.of_forall fun u => ?_)
    simp only [gfix]
    rw [integral_const_mul]
  simp only [gfix_cg] at hfix hi0
  constructor
  · refine (hm.integrable_comp_of_integrable hi0).congr (Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply, hS, hfl]
  · have h := integral_map hm.measurable.aemeasurable (f := fun u => exp (-(β * (bg t a l).act (cut u))) * gfix (siteHaar X₁) B₁.gact G₁ β (hub (cut u))) (by rw [hm.map_eq]; exact hi0.aestronglyMeasurable)
    rw [hm.map_eq, hfix] at h
    simp only [hS] at h
    simp only [hfl]
    exact h.symm

/-- **The average, exactly.** -/
theorem ave_eq (β : ℝ) : Integrable (fun u => exp (-(β * (bg t a l).act (cut u))) * M₁ β (hub (cut u))) (lkHaar (BX t a l)) ∧
    ∫ u, exp (-(β * (bg t a l).act (cut u))) * M₁ β (hub (cut u)) ∂lkHaar (BX t a l) = 4 * I0 t a l β := by
  unfold M₁
  simp only [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun e _ => (one_flip β e).1, ?_⟩
  rw [integral_finsetSum _ fun e _ => (one_flip β e).1]
  simp only [(one_flip β _).2]
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Bool × Bool) = 4 from rfl, nsmul_eq_mul]
  norm_num

/-- The twisted partition function of the box, in the variable `u`. -/
def Zb (t a l : ℕ) (β : ℝ) : ℝ := ∫ u, exp (-(β * (bg t a l).act u)) ∂lkHaar (BX t a l)

theorem Zb_cut (β : ℝ) : Zb t a l β = ∫ u, exp (-(β * (bg t a l).act (cut u))) ∂lkHaar (BX t a l) := by
  have hc : Continuous fun u : Lk (BX t a l) => exp (-(β * (bg t a l).act u)) := by have := (bg t a l).continuous_act; fun_prop
  exact integral_cut hc fun g u => by rw [Bg.act_gact]

/-! ## Two inequalities at one coupling -/

/-- **The box and the integral with the holonomies fixed**, up to `e^{−βs}`. -/
theorem between {ε s β : ℝ} (hβ : 0 < β) (hav : ∀ u : Lk (BX t a l), (bg t a l).act (cut u) < s → |om β * M₁ β (hub (cut u)) - n₀| ≤ ε * n₀) (hε0 : 0 ≤ ε) :
    n₀ * (1 - ε) * Zb t a l β ≤ om β * (4 * I0 t a l β) + n₀ * exp (-(β * s)) ∧ om β * (4 * I0 t a l β) ≤ n₀ * (1 + ε) * Zb t a l β + 4 * om β * exp (-(β * s)) := by
  have hn := n₀_pos
  have ho := om_pos hβ
  obtain ⟨hi, he⟩ := ave_eq (t := t) (a := a) (l := l) β
  have hcx : Continuous fun u : Lk (BX t a l) => exp (-(β * (bg t a l).act (cut u))) := by have := continuous_cutAct (t := t) (a := a) (l := l); fun_prop
  have hix : Integrable (fun u : Lk (BX t a l) => exp (-(β * (bg t a l).act (cut u)))) (lkHaar (BX t a l)) := compact_integrable hcx
  rw [← he, Zb_cut]
  constructor
  · have h := integral_mono (hix.const_mul (n₀ * (1 - ε))) ((hi.const_mul (om β)).add (integrable_const (n₀ * exp (-(β * s))))) fun u => ?_
    · rw [integral_const_mul, integral_add' (hi.const_mul (om β)) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at h
      exact h
    · set x := exp (-(β * (bg t a l).act (cut u))) with hx
      have hx0 : 0 < x := exp_pos _
      show n₀ * (1 - ε) * x ≤ om β * (x * M₁ β (hub (cut u))) + n₀ * exp (-(β * s))
      by_cases hu : (bg t a l).act (cut u) < s
      · have h1 := (abs_le.1 (hav u hu)).1
        have h2 : 0 ≤ n₀ * exp (-(β * s)) := by positivity
        nlinarith
      · have h1 : x ≤ exp (-(β * s)) := exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (not_lt.1 hu) hβ.le))
        have h2 : 0 ≤ om β * (x * M₁ β (hub (cut u))) := by have := M₁_nonneg β (hub (cut u)); positivity
        have h3 : n₀ * (1 - ε) * x ≤ n₀ * x := by nlinarith [mul_pos hn hx0]
        have h4 := mul_le_mul_of_nonneg_left h1 hn.le
        linarith
  · have h := integral_mono (hi.const_mul (om β)) ((hix.const_mul (n₀ * (1 + ε))).add (integrable_const (4 * om β * exp (-(β * s))))) fun u => ?_
    · rw [integral_const_mul, integral_add' (hix.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at h
      exact h
    · set x := exp (-(β * (bg t a l).act (cut u))) with hx
      have hx0 : 0 < x := exp_pos _
      show om β * (x * M₁ β (hub (cut u))) ≤ n₀ * (1 + ε) * x + 4 * om β * exp (-(β * s))
      by_cases hu : (bg t a l).act (cut u) < s
      · have h1 := (abs_le.1 (hav u hu)).2
        have h2 : 0 ≤ 4 * om β * exp (-(β * s)) := by positivity
        nlinarith
      · have h1 : x ≤ exp (-(β * s)) := exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (not_lt.1 hu) hβ.le))
        have h2 := M₁_le hβ.le (hub (cut u))
        have h3 := M₁_nonneg β (hub (cut u))
        have h4 : x * M₁ β (hub (cut u)) ≤ exp (-(β * s)) * 4 := mul_le_mul h1 h2 h3 (exp_pos _).le
        have h5 := mul_le_mul_of_nonneg_left h4 ho.le
        have h6 : 0 ≤ n₀ * (1 + ε) * x := by positivity
        linarith

/-- The factor of one site. -/
def wB (β : ℝ) : ℝ := (√β) ^ 12 * gam β ^ 3

/-- The Gaussian of the box. -/
def Iq (t a l : ℕ) [NeZero t] [NeZero a] [NeZero l] : ℝ := ∫ h : QS (Fr t a l), exp (-qh h)

/-- The powers of `β` and of `gam β` fit. -/
theorem powers {β : ℝ} (hβ : 0 < β) :
    wB β ^ Fintype.card (BX t a l) * (om β * I0 t a l β) = (√β) ^ (4 * Fintype.card (Fr t a l)) * ∫ w : QS (Fr t a l), exp (-(β * fh w)) := by
  rw [fh_integral hβ, card_free]
  show _ = _ * (gam β ^ _ * I0 t a l β)
  unfold wB om
  ring

/-- **The scaled box is a number that does not depend on `β`, up to a factor.** -/
theorem box_near {ε s β : ℝ} (hβ : 0 < β) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hI : 0 < Iq t a l) (hav : ∀ u : Lk (BX t a l), (bg t a l).act (cut u) < s → |om β * M₁ β (hub (cut u)) - n₀| ≤ ε * n₀)
    (hJ : (1 - 3 * ε) * Iq t a l ≤ (√β) ^ (4 * Fintype.card (Fr t a l)) * ∫ w : QS (Fr t a l), exp (-(β * fh w)) ∧
      (√β) ^ (4 * Fintype.card (Fr t a l)) * ∫ w : QS (Fr t a l), exp (-(β * fh w)) ≤ (1 + 3 * ε) * Iq t a l)
    (hs : (n₀ + 4 * om β) * wB β ^ Fintype.card (BX t a l) * exp (-(β * s)) ≤ ε * Iq t a l) :
    |wB β ^ Fintype.card (BX t a l) * Zb t a l β - 4 * Iq t a l / n₀| ≤ 5 * ε * (4 * Iq t a l / n₀) := by
  have hn := n₀_pos
  have ho := om_pos hβ
  obtain ⟨b1, b2⟩ := between hβ hav hε0
  rw [← powers hβ] at hJ
  set W := wB β ^ Fintype.card (BX t a l) with hW
  have hW0 : 0 < W := pow_pos (mul_pos (pow_pos (sqrt_pos.2 hβ) _) (pow_pos (gam_pos hβ) _)) _
  set I := Iq t a l
  set Z := Zb t a l β
  set e := exp (-(β * s)) with he
  have he0 : 0 < e := exp_pos _
  have c1 := mul_le_mul_of_nonneg_left b1 hW0.le
  have c2 := mul_le_mul_of_nonneg_left b2 hW0.le
  have s1 : W * (n₀ * e) ≤ ε * I := le_trans (by nlinarith [mul_pos (mul_pos ho hW0) he0]) hs
  have s2 : W * (4 * om β * e) ≤ ε * I := le_trans (by nlinarith [mul_pos (mul_pos hn hW0) he0]) hs
  obtain ⟨j1, j2⟩ := hJ
  have d1 : (1 - ε) * (n₀ * (W * Z)) ≤ (4 + 13 * ε) * I := by nlinarith
  have d2 : (4 - 13 * ε) * I ≤ (1 + ε) * (n₀ * (W * Z)) := by nlinarith
  have hx : W * Z = n₀ * (W * Z) / n₀ := by field_simp
  rw [hx, ← sub_div, abs_div, abs_of_pos hn, mul_div_assoc', div_le_div_iff_of_pos_right hn]
  set y := n₀ * (W * Z)
  rw [abs_le]
  constructor
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hε0 hI.le, mul_nonneg (mul_nonneg hε0 hε0) hI.le]
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hε0 hI.le, mul_nonneg (mul_nonneg hε0 hε0) hI.le, mul_nonneg (mul_nonneg hε0 (sub_nonneg.2 hε)) hI.le]

/-! ## The sizes -/

omit [NeZero t] [NeZero a] [NeZero l] in
theorem card_le {m : ℕ} (hm : ∀ μ, side t a l μ ≤ m) : (Fintype.card (BX t a l) : ℝ) ≤ m ^ 4 := by
  have h0 : t ≤ m := hm 0
  have h1 : a ≤ m := hm 1
  have h2 : l ≤ m := hm 2
  have : Fintype.card (BX t a l) ≤ m ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc t * (a * (l * l)) ≤ m * (m * (m * m)) := by gcongr
      _ = m ^ 4 := by ring
  exact_mod_cast this

theorem free_le {m : ℕ} (hm : ∀ μ, side t a l μ ≤ m) : (Fintype.card (Fr t a l) : ℝ) ≤ 4 * m ^ 4 := by
  have h := card_le hm
  have h1 := one_le_pow₀ (n := 4) (m_pos hm)
  rw [card_free]; push_cast; linarith

theorem Kd_le {m : ℕ} (hm : ∀ μ, side t a l μ ≤ m) : (Fintype.card (Kd t a l) : ℝ) ≤ 21 * m ^ 4 := by
  have h := card_le hm
  have h1 := one_le_pow₀ (n := 4) (m_pos hm)
  have e : Fintype.card (Kd t a l) = 16 * Fintype.card (BX t a l) + (1 + (3 * Fintype.card (BX t a l) + 1)) := by
    rw [Fintype.card_sum, Fintype.card_sum, card_free, Fintype.card_prod, show Fintype.card (Fin 4 × Fin 4) = 16 from rfl, show Fintype.card X₁ = 1 from rfl]; ring
  rw [e]; push_cast; linarith

/-- Powers of a power of `m` are below `e^{K m⁵}`. -/
theorem pow_le_exp {A b M : ℝ} {n : ℕ} (hA : 0 ≤ A) (hM : 1 ≤ M) (hb : 0 ≤ b) (hn : (n : ℝ) ≤ b * M ^ 4) : (A * M ^ 8) ^ n ≤ exp (b * (A + 8) * M ^ 5) := by
  have h1 : A * M ^ 8 ≤ exp ((A + 8) * M) := by
    have a1 : A ≤ exp A := (by linarith : A ≤ A + 1).trans (add_one_le_exp A)
    have a2 : M ^ 8 ≤ exp (8 * M) := by
      have : M ≤ exp M := (by linarith : M ≤ M + 1).trans (add_one_le_exp M)
      calc M ^ 8 ≤ exp M ^ 8 := pow_le_pow_left₀ (by linarith) this 8
        _ = exp (8 * M) := by rw [← exp_nat_mul]; norm_num
    calc A * M ^ 8 ≤ exp A * exp (8 * M) := mul_le_mul a1 a2 (by positivity) (exp_pos _).le
      _ = exp (A + 8 * M) := (exp_add _ _).symm
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  calc (A * M ^ 8) ^ n ≤ exp ((A + 8) * M) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = exp (n * ((A + 8) * M)) := (exp_nat_mul _ n).symm
    _ ≤ _ := by
        refine exp_le_exp.2 ?_
        calc (n : ℝ) * ((A + 8) * M) ≤ b * M ^ 4 * ((A + 8) * M) := mul_le_mul_of_nonneg_right hn (by positivity)
          _ = _ := by ring

/-- A power of `β` against `e^{−βs}`. -/
theorem pow_beta {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) {n : ℕ} (hn : 0 < n) : β ^ n * exp (-(β * s)) ≤ (2 * n / s) ^ n * exp (-(β * s / 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : β ≤ 2 * n / s * exp (β * s / (2 * n)) := by
    have : β * s / (2 * n) ≤ exp (β * s / (2 * n)) := (by linarith : β * s / (2 * n) ≤ β * s / (2 * n) + 1).trans (add_one_le_exp _)
    calc β = 2 * n / s * (β * s / (2 * n)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 := pow_le_pow_left₀ hβ.le h1 n
  rw [mul_pow, ← exp_nat_mul] at h2
  calc β ^ n * exp (-(β * s)) ≤ (2 * n / s) ^ n * exp (n * (β * s / (2 * n))) * exp (-(β * s)) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = (2 * n / s) ^ n * exp (-(β * s / 2)) := by
        rw [mul_assoc, ← exp_add]; congr 2; field_simp; ring

/-- The Gaussian integral of one quaternion. -/
def k₀ : ℝ := ∫ x : ℍ[ℝ], exp (-‖x‖ ^ 2)

theorem k₀_pos : 0 < k₀ := integral_exp_pos (by simpa using integrable_exp_norm_sq (volume : Measure ℍ[ℝ]) one_pos)

open scoped Bg in
/-- **The Gaussian of the box is not too small.** -/
theorem Iq_low {c : ℝ} (hc : 0 < c) (hlow : ∀ w : QS (Fr t a l), c * ‖w - 1‖ ^ 2 ≤ fh w) : (k₀ / (32 * Fintype.card (Kd t a l)) ^ 2) ^ Fintype.card (Fr t a l) ≤ Iq t a l := by
  have hK : (0 : ℝ) < Fintype.card (Kd t a l) := by
    have : Nonempty (Kd t a l) := ⟨Sum.inr (Sum.inl (0, 0, 0, 0))⟩
    exact_mod_cast Fintype.card_pos
  set C : ℝ := 32 * Fintype.card (Kd t a l) with hC
  have hC0 : 0 < C := by positivity
  have h1 : ∫ x : ℍ[ℝ], exp (-(C * ‖x‖ ^ 2)) = k₀ / C ^ 2 := by
    have h := scale_norm_sq (volume : Measure ℍ[ℝ]) hC0 0
    simp only [sub_zero] at h
    rw [Quaternion.finrank_eq_four, show (√C) ^ 4 = C ^ 2 by rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt hC0.le]] at h
    rw [eq_div_iff (by positivity), mul_comm]; exact h
  have h2 : (k₀ / C ^ 2) ^ Fintype.card (Fr t a l) = ∫ h : QS (Fr t a l), ∏ e, exp (-(C * ‖h e‖ ^ 2)) := by
    rw [← h1]; exact (integral_fintype_prod_volume_eq_pow (ι := Fr t a l) fun x : ℍ[ℝ] => exp (-(C * ‖x‖ ^ 2))).symm
  rw [h2]
  refine integral_mono (Integrable.fintype_prod (f := fun (_ : Fr t a l) (x : ℍ[ℝ]) => exp (-(C * ‖x‖ ^ 2))) fun _ => integrable_exp_norm_sq volume hC0) ((qh_form hc hlow).integrable_one volume) fun h => ?_
  show ∏ e, exp (-(C * ‖h e‖ ^ 2)) ≤ exp (-qh h)
  rw [← exp_sum, exp_le_exp, Finset.sum_neg_distrib, neg_le_neg_iff, ← Finset.mul_sum]
  refine (qh_up h).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
  have hne : Nonempty (Fr t a l) := Fintype.card_pos_iff.1 (by rw [card_free]; omega)
  obtain ⟨e, he⟩ := Finite.exists_max fun e => ‖h e‖
  have h3 : ‖h‖ ≤ ‖h e‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 he
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (Finset.single_le_sum (f := fun e => ‖h e‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ e))

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.ave_eq
#print axioms RH.TwistedTorus.box_near
#print axioms RH.TwistedTorus.Iq_low
