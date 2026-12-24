import Vendor.Whole.Dec23.RotorGap.SimonLieb

/-!
# From one box to exponential decay of the two-point function of rotors at zero field

* `twoPt J x y`: the zero-field two-point function `⟨s x · s y⟩` of rotors on a finite set with couplings `J`; it lies in `[0, 1]` for
  `J ≥ 0` (`twoPt_nonneg`, `abs_twoPt_le_one`), is symmetric, and a component of a spin has mean zero (`ev_comp`).
* `SmallBox m β`: for one radius `n`, the mean of a component of the central spin of a box of radius `n` of the square lattice, given the
  spins outside, is at most `ε` with `81 β n² ε ≤ 1/2`, whatever the couplings in `[0, β]` and the spins outside.
* `decay_of_smallBox`: `SmallBox m β` gives exponential decay of `twoPt` on every finite graph with couplings in `[0, β]` that looks like
  the square lattice near each site, at one rate, for every number of components.
* `smallBox_high`: `SmallBox m β` holds for `β ≤ 1/162`, for every number of components, two included.
* `smallBox`: `SmallBox (k + 1) β` holds for every `β`: spins with three components or more.

Why it is here: it is the finite-box criterion for the gap, and its proof for three components or more at every coupling.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Filter Topology MeasureTheory RH.RotorLeeYang

variable {m k : ℕ} {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}

/-! ## The two-point function -/

/-- The two-point function `⟨s x · s y⟩` of rotors with `m + 2` components at zero field. -/
noncomputable def twoPt (m : ℕ) (J : V → V → ℝ) (x y : V) : ℝ :=
  ev (m := m) J 0 (fun s => dotR (s x) (s y)) / ev (m := m) J 0 fun _ => 1

theorem twoPt_comm (m : ℕ) (J : V → V → ℝ) (x y : V) : twoPt m J x y = twoPt m J y x := by
  simp only [twoPt, dotR_comm]

theorem ev_twist {i j : Fin (m + 2)} (hij : i ≠ j) (J : V → V → ℝ) (t : ℝ) {F : (V → Rotor m) → ℝ} (hF : Continuous F) :
    ev J 0 (fun s => F (twist hij (fun _ => 1) t s)) = ev J 0 F := by
  have hc : Continuous fun s : V → Rotor m => F s * Real.exp (pairE J s) := hF.mul (Real.continuous_exp.comp (continuous_pairE J))
  rw [ev_eq, ev_eq, ← integral_twist hij (fun _ => 1) t hc]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  congr 2
  exact pairE_congr fun x y _ _ => by simp only [twist, dotR_turn]

theorem continuous_prod (i j : Fin (m + 2)) (x y : V) : Continuous fun s : V → Rotor m => comp i (s x) * comp j (s y) :=
  ((continuous_comp i).comp (continuous_apply x)).mul ((continuous_comp j).comp (continuous_apply y))

/-- All the components have the same two-point function. -/
theorem ev_comp_eq (J : V → V → ℝ) (i : Fin (m + 2)) (x y : V) :
    ev (m := m) J 0 (fun s => comp i (s x) * comp i (s y)) = ev (m := m) J 0 fun s => comp 0 (s x) * comp 0 (s y) := by
  by_cases hi : i = 0
  · rw [hi]
  have h0 : (0 : Fin (m + 2)) ≠ i := fun h => hi h.symm
  rw [← ev_twist h0 J (Real.pi / 2) (continuous_prod 0 0 x y)]
  congr 1; funext s
  have e : ∀ v, comp 0 (twist h0 (fun _ => 1) (Real.pi / 2) s v) = -comp i (s v) := fun v => by
    simp only [twist, mul_one, comp_turn, if_true, if_neg h0, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [e, e]; ring

theorem ev_dotR (J : V → V → ℝ) (x y : V) :
    ev (m := m) J 0 (fun s => dotR (s x) (s y)) = ((m : ℝ) + 2) * ev (m := m) J 0 fun s => comp 0 (s x) * comp 0 (s y) := by
  have e : (fun s : V → Rotor m => dotR (s x) (s y)) = fun s => ∑ i, comp i (s x) * comp i (s y) := rfl
  rw [e, ev_sum J _ fun i _ => continuous_prod i i x y]
  simp only [ev_comp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- A component of a spin has mean zero at zero field. -/
theorem ev_comp (J : V → V → ℝ) (i : Fin (m + 2)) (x : V) : ev (m := m) J 0 (fun s => comp i (s x)) = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h := ev_twist hj.symm J Real.pi ((continuous_comp i).comp (continuous_apply x))
  have e : (fun s : V → Rotor m => (comp i ∘ fun s => s x) (twist hj.symm (fun _ => 1) Real.pi s)) = fun s => (-1) * comp i (s x) := by
    funext s
    simp only [Function.comp, twist, mul_one, comp_turn, if_true, if_neg hj.symm, Real.cos_pi, Real.sin_pi]; ring
  rw [e, ev_const_mul] at h
  have h2 : ev (m := m) J 0 (comp i ∘ fun s => s x) = ev (m := m) J 0 fun s => comp i (s x) := rfl
  rw [h2] at h
  linarith

/-- The two-point function is `≥ 0` for couplings `≥ 0`. -/
theorem twoPt_nonneg (hJ : ∀ x y, 0 ≤ J x y) (x y : V) : 0 ≤ twoPt m J x y := by
  rw [twoPt, ev_dotR]
  exact div_nonneg (mul_nonneg (by positivity) (ev_prod_nonneg hJ x y)) (ev_one_pos J 0).le

theorem abs_ev_le (J : V → V → ℝ) {F : (V → Rotor m) → ℝ} (hF : Continuous F) (h : ∀ s, |F s| ≤ 1) : |ev J 0 F| ≤ ev (m := m) J 0 fun _ => 1 := by
  rw [abs_le]
  constructor
  · have := ev_mono J (F := fun _ => (-1 : ℝ) * 1) continuous_const hF fun s => by have := (abs_le.1 (h s)).1; linarith
    rw [ev_const_mul] at this; linarith
  · exact ev_mono J hF continuous_const fun s => (abs_le.1 (h s)).2

/-- The two-point function is at most one. -/
theorem abs_twoPt_le_one (J : V → V → ℝ) (x y : V) : |twoPt m J x y| ≤ 1 := by
  rw [twoPt, abs_div, abs_of_pos (ev_one_pos J 0), div_le_one (ev_one_pos J 0)]
  exact abs_ev_le J (continuous_dotR x y) fun s => abs_dotR_le _ _

/-! ## The criterion -/

/-- **One box.** For some radius `n` and some `ε` with `81 β n² ε ≤ 1/2`: in every graph whose couplings lie in `[0, β]` and form a piece of
the square lattice up to distance `n + 1` from a site, the mean of the first component of the spin at that site, given the spins at
distance `n` or more, is at most `ε`, whatever those spins. It is the hypothesis of `decay_of_smallBox`. -/
def SmallBox (m : ℕ) (β : ℝ) : Prop :=
  ∃ (n : ℕ) (ε : ℝ), 1 ≤ n ∧ 0 ≤ ε ∧ 81 * β * (n : ℝ) ^ 2 * ε ≤ 1 / 2 ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (pos : V → ℤ × ℤ), Loc J β pos (n + 1) → ∀ x₀, pos x₀ = 0 → ∀ p : V → Rotor m,
      |mR J (ball pos n) p fun s => comp 0 (s x₀)| ≤ ε * mR J (ball pos n) p fun _ => 1

/-- One step out of a box halves the correlation. -/
theorem half_step {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : 81 * β * (n : ℝ) ^ 2 * ε ≤ 1 / 2)
    {pos : V → ℤ × ℤ} (h : Loc J β pos (n + 1)) {x₀ y : V} (hx₀ : pos x₀ = 0) (hy : n < rad pos y)
    (hmean : ∀ p : V → Rotor m, |mR J (ball pos n) p fun s => comp 0 (s x₀)| ≤ ε * mR J (ball pos n) p fun _ => 1) :
    ∃ c, rad pos c ≤ n + 1 ∧ ev (m := m) J 0 (fun s => comp 0 (s x₀) * comp 0 (s y)) ≤ 1 / 2 * ev (m := m) J 0 fun s => comp 0 (s c) * comp 0 (s y) := by
  classical
  have hr0 : rad pos x₀ = 0 := by simp [rad, hx₀]
  let C : V → ℝ := fun c => ev (m := m) J 0 fun s => comp 0 (s c) * comp 0 (s y)
  have hC : ∀ c, 0 ≤ C c := fun c => ev_prod_nonneg h.nonneg c y
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun c => rad pos c ≤ n + 1) C ⟨x₀, by simp [hr0]; omega⟩
  refine ⟨c, (Finset.mem_filter.1 hc).2, ?_⟩
  set A : Finset V := Finset.univ.filter fun v => (n : ℤ) < rad pos v with hA
  have hmemA : ∀ v, v ∈ A ↔ (n : ℤ) < rad pos v := fun v => by simp [hA]
  have hcross : ∀ b, b ∉ A → ∀ c ∈ A, J b c ≠ 0 → |(pos b).1 - (pos c).1| ≤ 1 ∧ |(pos b).2 - (pos c).2| ≤ 1 := fun b hb c hc hJ => by
    rw [hmemA, not_lt] at hb
    refine h.near b (by push_cast; omega) c (fun e => ?_) hJ
    rw [e] at hb; exact absurd ((hmemA c).1 hc) (not_lt.2 hb)
  have h1 := simon_lieb (m := m) h.symm h.nonneg (A := A) (B := ball pos n) (x := x₀) (y := y)
    (Finset.disjoint_left.2 fun v hv hv' => by have := (hmemA v).1 hv; have := mem_ball.1 hv'; omega)
    (by rw [hmemA, hr0]; omega) ((hmemA y).2 hy) (fun b hb c hc hJ hbB => by
      have h2 := abs_le.1 (rad_sub_le (hcross b hb c hc hJ))
      have h3 := mem_ball.1 hbB
      have h4 := (hmemA c).1 hc
      omega) hε hmean
  refine h1.trans ?_
  have term : ∀ b ∈ Aᶜ, ∀ c' ∈ A, J b c' * (ε * C c') ≤ if c' ∈ boxAt pos (pos b) 1 then β * (ε * C c) else 0 := by
    intro b hb c' hc'
    have hb' := Finset.mem_compl.1 hb
    by_cases hJ : J b c' = 0
    · rw [hJ, zero_mul]
      split_ifs
      · exact mul_nonneg hβ (mul_nonneg hε (hC c))
      · exact le_rfl
    have h2 := hcross b hb' c' hc' hJ
    have h3 : c' ∈ boxAt pos (pos b) 1 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [abs_sub_comm]; exact_mod_cast h2.1
      · rw [abs_sub_comm]; exact_mod_cast h2.2
    rw [if_pos h3]
    have h4 := abs_le.1 (rad_sub_le h2)
    rw [hmemA, not_lt] at hb'
    have h5 : C c' ≤ C c := hmax c' (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
    exact mul_le_mul (h.le b c') (mul_le_mul_of_nonneg_left h5 hε) (mul_nonneg hε (hC c')) hβ
  have hb0 : 0 ≤ β * (ε * C c) := mul_nonneg hβ (mul_nonneg hε (hC c))
  have h2 : ∑ b ∈ Aᶜ, ∑ c' ∈ A, J b c' * (ε * C c') ≤ ∑ b ∈ Aᶜ, 9 * (β * (ε * C c)) := by
    refine Finset.sum_le_sum fun b hb => (Finset.sum_le_sum fun c' hc' => term b hb c' hc').trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hb0
    have h3 : (A.filter fun c' => c' ∈ boxAt pos (pos b) 1).card ≤ (boxAt pos (pos b) 1).card :=
      Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
    have h4 := card_boxAt_le h.inj (pos b) (zero_le_one' ℝ)
    calc ((A.filter fun c' => c' ∈ boxAt pos (pos b) 1).card : ℝ) ≤ (boxAt pos (pos b) 1).card := by exact_mod_cast h3
      _ ≤ 9 := h4.trans (by norm_num)
  refine h2.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h5 : ((Aᶜ : Finset V).card : ℝ) ≤ 9 * (n : ℝ) ^ 2 := by
    have h6 : Aᶜ ⊆ boxAt pos (0, 0) n := fun v hv => by
      have hv' := Finset.mem_compl.1 hv
      rw [hmemA, not_lt] at hv'
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp only [Int.cast_zero, sub_zero]; exact_mod_cast (le_max_left _ _).trans hv'
      · simp only [Int.cast_zero, sub_zero]; exact_mod_cast (le_max_right _ _).trans hv'
    calc ((Aᶜ : Finset V).card : ℝ) ≤ (boxAt pos (0, 0) n).card := by exact_mod_cast Finset.card_le_card h6
      _ ≤ (2 * n + 1) ^ 2 := card_boxAt_le h.inj _ (by positivity)
      _ ≤ (3 * n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  calc ((Aᶜ : Finset V).card : ℝ) * (9 * (β * (ε * C c))) ≤ 9 * (n : ℝ) ^ 2 * (9 * (β * (ε * C c))) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = 81 * β * (n : ℝ) ^ 2 * ε * C c := by ring
    _ ≤ 1 / 2 * C c := mul_le_mul_of_nonneg_right hsmall (hC c)

/-- **One box gives exponential decay.** From `SmallBox m β` there are `n` and `μ > 0` such that on every finite set with couplings in
`[0, β]` and coordinates `pos x` around each site `x` in which the couplings form a piece of the square lattice up to distance `n + 1`,
`0 ≤ ⟨s x · s y⟩ ≤ 2 (m + 2) e^{-μ |pos x y|}`. -/
theorem decay_of_smallBox {β : ℝ} (hβ : 0 ≤ β) (H : SmallBox m β) : ∃ (n : ℕ) (μ : ℝ), 1 ≤ n ∧ 0 < μ ∧ μ * (n + 1) = Real.log 2 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (J : V → V → ℝ) (pos : V → V → ℤ × ℤ), (∀ x, Loc J β (pos x) (n + 1)) → (∀ x, pos x x = 0) →
      (∀ x c y, rad (pos x) y ≤ rad (pos x) c + rad (pos c) y) → ∀ x y,
        0 ≤ twoPt m J x y ∧ twoPt m J x y ≤ 2 * (m + 2) * Real.exp (-μ * rad (pos x) y) := by
  obtain ⟨n, ε, hn, hε, hsmall, hmean⟩ := H
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨n, Real.log 2 / (n + 1), hn, div_pos hlog hn1, by field_simp, fun V _ _ J pos hloc h0 htri x y => ?_⟩
  have hJ := (hloc x).nonneg
  refine ⟨twoPt_nonneg hJ x y, ?_⟩
  set Z := ev (m := m) J 0 fun _ : V → Rotor m => 1 with hZ
  have hZpos : 0 < Z := ev_one_pos J 0
  have key : ∀ (j : ℕ) (x : V), (j * (n + 1) : ℤ) ≤ rad (pos x) y → ev (m := m) J 0 (fun s => comp 0 (s x) * comp 0 (s y)) ≤ (1 / 2) ^ j * Z := by
    intro j
    induction j with
    | zero =>
      intro x _
      rw [pow_zero, one_mul]
      refine (le_abs_self _).trans (abs_ev_le J (continuous_prod0 x y) fun s => ?_)
      rw [abs_mul]; exact mul_le_one₀ (abs_comp_le _ _) (abs_nonneg _) (abs_comp_le _ _)
    | succ j ih =>
      intro x hx
      push_cast at hx
      have hx1 : ((j : ℤ) + 1) * (n + 1) = j * (n + 1) + (n + 1) := by ring
      have hjn : (0 : ℤ) ≤ j * (n + 1) := by positivity
      obtain ⟨c, hc, hle⟩ := half_step hβ hn hε hsmall (hloc x) (h0 x) (y := y) (by omega) (hmean V J (pos x) (hloc x) x (h0 x))
      have h2 := ih c (by have := htri x c y; omega)
      calc _ ≤ 1 / 2 * ((1 / 2) ^ j * Z) := hle.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = _ := by rw [pow_succ]; ring
  have hr : 0 ≤ rad (pos x) y := le_max_of_le_left (abs_nonneg _)
  set r := rad (pos x) y with hrdef
  set j := (r / (n + 1)).toNat with hj
  have hq : 0 ≤ r / (n + 1 : ℤ) := Int.ediv_nonneg hr (by positivity)
  have hj1 : (j : ℤ) = r / (n + 1) := Int.toNat_of_nonneg hq
  have hj2 : (j * (n + 1) : ℤ) ≤ r := by rw [hj1]; exact Int.ediv_mul_le _ (by positivity)
  have hj3 : r < (j + 1) * (n + 1 : ℤ) := by rw [hj1]; exact Int.lt_ediv_add_one_mul_self _ (by positivity)
  have h1 := key j x hj2
  have hexp : ((1 : ℝ) / 2) ^ j ≤ 2 * Real.exp (-(Real.log 2 / (n + 1)) * r) := by
    have e : ((1 : ℝ) / 2) ^ j = 2 * Real.exp (-((j + 1) * Real.log 2)) := by
      rw [Real.exp_neg, show ((j : ℝ) + 1) * Real.log 2 = ((j + 1 : ℕ) : ℝ) * Real.log 2 by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log two_pos, pow_succ, one_div, inv_pow]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    have h2 : (r : ℝ) ≤ (j + 1) * (n + 1) := by exact_mod_cast hj3.le
    have h3 : (r : ℝ) / (n + 1) ≤ j + 1 := (div_le_iff₀ hn1).2 h2
    have h4 := mul_le_mul_of_nonneg_left h3 hlog.le
    calc -((j + 1) * Real.log 2) ≤ -(Real.log 2 * (r / (n + 1))) := by linarith
      _ = _ := by ring
  rw [twoPt, ev_dotR, div_le_iff₀ hZpos]
  calc ((m : ℝ) + 2) * ev (m := m) J 0 (fun s => comp 0 (s x) * comp 0 (s y)) ≤ (m + 2) * ((1 / 2) ^ j * Z) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (m + 2) * (2 * Real.exp (-(Real.log 2 / (n + 1)) * r) * Z) := by gcongr
    _ = _ := by ring

/-! ## The box at high temperature, and at every temperature for three components or more -/

theorem mean_le_one (J : V → V → ℝ) (B : Finset V) (x : V) (p : V → Rotor m) :
    |mR J B p fun s => comp 0 (s x)| ≤ 1 * mR J B p fun _ => 1 := by
  have hf : Continuous fun s : V → Rotor m => comp 0 (s x) := (continuous_comp 0).comp (continuous_apply x)
  rw [one_mul]
  unfold mR
  refine abs_integral_le_integral_abs.trans (integral_mono (integrable_mR _ J p hf).abs (integrable_mR _ J p continuous_const) fun s => ?_)
  simp only
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_comp_le 0 _) (Real.exp_nonneg _)

/-- **High temperature**: a box of one site is enough for `β ≤ 1/162`, for every number of components. -/
theorem smallBox_high (m : ℕ) {β : ℝ} (h1 : β ≤ 1 / 162) : SmallBox m β :=
  ⟨1, 1, le_rfl, zero_le_one, by norm_num; linarith, fun V _ _ J _ _ x₀ _ p => mean_le_one J _ x₀ p⟩

/-- **Every temperature, for three components or more**: some box is small. -/
theorem smallBox (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) : SmallBox (k + 1) β := by
  obtain ⟨N₀, hN₀, h⟩ := mean_le_pow hβ (ε := 1 / 16) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (162 * β * (N₀ : ℝ) ^ 2)
  have hpos : 1 ≤ N₀ * 2 ^ K := Nat.mul_pos (by omega) (by positivity)
  refine ⟨N₀ * 2 ^ K, (1 / 16) ^ K, hpos, by positivity, ?_, fun V _ _ J pos hl x₀ hx₀ p => h K k V J pos _ hl (by omega) x₀ hx₀ p⟩
  have h4 : (K : ℝ) ≤ 4 ^ K := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have e : 81 * β * ((N₀ * 2 ^ K : ℕ) : ℝ) ^ 2 * (1 / 16) ^ K = 81 * β * (N₀ : ℝ) ^ 2 / 4 ^ K := by
    have h16 : (16 : ℝ) ^ K = 4 ^ K * 4 ^ K := by rw [← mul_pow]; norm_num
    have h2 : ((2 : ℝ) ^ K) ^ 2 = 4 ^ K := by rw [← pow_mul, mul_comm K 2, pow_mul]; norm_num
    push_cast
    rw [mul_pow, h2, one_div, inv_pow, h16]
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  linarith

end RH.RotorGap
