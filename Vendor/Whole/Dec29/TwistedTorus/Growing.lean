import Vendor.Whole.Dec29.TwistedTorus.BoxRate
import Vendor.Whole.Dec29.TwistedTorus.Doubling

/-!
# The steps from `l` to `2l` up to an `l` that grows with the coupling

Tom, 2026-12-29: "Let l grow. Make β₀(l) explicit, so the steps reach an l that grows with β".

* `box_explicit`: for every box with sides at most `m` and `β ≥ K m³³` the twisted partition function is its weak-coupling limit up to the factor `11ε`, and with a second unit of flux it is below `2ε` of it.
* **`pass_growing`**: there is one `K` such that for every `l ≥ 1`, every `β ≥ K l⁶⁶` and every length `2ʲ ≥ 64 l²` the torus `l` passes. So `β₀(l) = K l⁶⁶`; `pass_up_to` says it as `l ≤ c β^{1/66}`.
* **`steps_growing`**: so the steps from `l` to `2l` hold for all `l` up to a power of `β`. In `first_steps` their number was fixed while `β` grew.
* **`gap_of_late_steps`**, `doublingStep_of_late`: what is left of the doubling is the steps with `2l > (β/K)^{1/66}`.

**Triviality check.** `first_steps` alone already gives some `l(β) → ∞`, with no rate, by waiting for each `β₀(n)`. New is the rate, and that one `K` serves every `l`: compactness is used on one site only, and all that depends on `l` is
a length of a path (`near_hub`), a number of links or a power of `m`.

**What is not computed.** `K` is one number for all `l` and `β`. It comes from compactness on the lattice of one site (`OneSite.lean`), so it exists and is not evaluated. The power `66` is what the proof gives (`33` for the side of
the box, twice because the length is `64 l²`), not what is true.

**What it is not.** The length `a(β)` at which the last box can pass is expected to grow like `e^{cβ}`. A power of `β` is far below it, so the steps that remain are nearly all of them in number: about `cβ/log 2` against `(log₂ β)/66`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory StatementsV3 Filter Topology Real RH.TransferOperator RH.OneBox RH.ToricCode

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {t a l : ℕ}

/-! ## The two partition functions, in the variable `u` -/

section box

variable [NeZero t] [NeZero a] [NeZero l]

theorem Z0_eq_Zb (β : ℝ) : Z0 l β t a = Zb t a l β := by
  show sigZ (fun μ => (bg t a l).τ μ) (bg t a l).s β = _
  exact Bg.sigZ_eq _ β

theorem Z1_eq_Zb' (β : ℝ) : Z1 l β t a = Zb' t a l β := by
  have hc : Continuous (sigAct (fun μ => shf t a l μ) (sB (t := t) (a := a) (l := l))) := by
    unfold sigAct plaq4
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
    exact (continuous_plaq 2).comp (by fun_prop)
  have h := integral_map (bg t a l).mp_field.measurable.aemeasurable (f := fun U : Lk (BX t a l) => exp (-(β * sigAct (fun μ => shf t a l μ) sB U)))
    (by rw [(bg t a l).mp_field.map_eq]; exact (by fun_prop : Continuous fun U : Lk (BX t a l) => exp (-(β * sigAct (fun μ => shf t a l μ) sB U))).aestronglyMeasurable)
  rw [(bg t a l).mp_field.map_eq] at h
  refine h.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
  have e : sigAct (fun μ => shf t a l μ) sB ((bg t a l).field u) = act' u := by
    unfold sigAct act'
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have h1 := (bg t a l).sign_face u x μ ν
    rw [← h1]
    show plaq 2 (sW x μ ν * s01 x μ ν * _) = plaq 2 (s01 x μ ν * (sW x μ ν * _))
    rw [← mul_assoc (s01 x μ ν), s01_central x μ ν (sW x μ ν)]
    rfl
  show exp (-(β * sigAct (fun μ => shf t a l μ) sB ((bg t a l).field u))) = _
  rw [e]

/-- The weak-coupling limit of the scaled box. -/
def Lim (t a l : ℕ) : ℝ := 2 * (√(2 * π) ^ 12) ^ Fintype.card (BX t a l) / detB t a l

theorem Lim_pos : 0 < Lim t a l := div_pos (mul_pos two_pos (pow_pos (pow_pos (sqrt_pos.2 (by positivity)) _) _)) detB_pos

end box

/-- **The twisted box at weak coupling, with a rate that is one power of its side.** -/
theorem box_explicit {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) → ∀ β, K * (m : ℝ) ^ 33 ≤ β →
    |wS β ^ Fintype.card (BX t a l) * Z0 l β t a - Lim t a l| ≤ 11 * ε * Lim t a l ∧ wS β ^ Fintype.card (BX t a l) * Z1 l β t a ≤ 2 * ε * Lim t a l := by
  obtain ⟨K, hK, h⟩ := box_rate hε0 (by linarith)
  refine ⟨K, hK, fun t a l m _ _ _ hm β hβ => ?_⟩
  obtain ⟨Λ, hΛ, h1⟩ := h t a l m hm
  have hL := Lim_pos (t := t) (a := a) (l := l)
  have h2 : |Lim t a l - Λ| ≤ 5 * ε * Λ := by
    have h3 : Tendsto (fun β => |wS β ^ Fintype.card (BX t a l) * Z0 l β t a - Λ|) atTop (𝓝 |Lim t a l - Λ|) := ((Z0_limit (t := t) (a := a) (l := l)).sub_const Λ).abs
    refine le_of_tendsto h3 ((eventually_ge_atTop (K * (m : ℝ) ^ 33)).mono fun β hβ => ?_)
    rw [Z0_eq_Zb]; exact (h1 β hβ).1
  obtain ⟨h3, h4⟩ := h1 β hβ
  rw [Z0_eq_Zb, Z1_eq_Zb']
  have h5 := (abs_le.1 h2).1
  have h6 : Λ * (1 - 5 * ε) ≤ Lim t a l := by linarith
  have h7 : Λ ≤ 20 / 19 * Lim t a l := by nlinarith
  have h8 : ε * Λ ≤ ε * (20 / 19 * Lim t a l) := mul_le_mul_of_nonneg_left h7 hε0.le
  constructor
  · have h9 := abs_sub_le (wS β ^ Fintype.card (BX t a l) * Zb t a l β) Λ (Lim t a l)
    rw [abs_sub_comm Λ] at h9
    refine h9.trans ((add_le_add h3 h2).trans ?_)
    nlinarith [mul_pos hε0 hL]
  · refine h4.trans (h8.trans ?_)
    nlinarith [mul_pos hε0 hL]

/-! ## The coloured waves are pure on a length `64 l²` -/

theorem wave_pure [NeZero a] [NeZero l] (h : 64 * l ^ 2 ≤ a) : 1 - 1 / 320 ≤ detB a (2 * a) l ^ 2 / detB (2 * a) (2 * a) l := by
  have : NeZero (2 * a) := ⟨by have := NeZero.pos a; omega⟩
  have hl1 : 1 ≤ l := NeZero.pos l
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hl0 : (0 : ℝ) < l := by linarith
  have ha : (64 : ℝ) * l ^ 2 ≤ a := by exact_mod_cast h
  have ha0 : (0 : ℝ) < a := by nlinarith
  refine le_trans ?_ (det_purity (t := a) (a := 2 * a) (l := l))
  have hs : √(4 / (l : ℝ) ^ 2) = 2 / l := by rw [show (4 : ℝ) / l ^ 2 = (2 / l) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [hs]
  set y : ℝ := a / (4 * l) with hy
  have hy1 : 16 * l ≤ y := by rw [hy, le_div_iff₀ (by positivity)]; nlinarith
  have hy0 : 0 < y := by linarith
  -- the power
  have h1 : y ^ 6 ≤ (1 + 2 / (l : ℝ)) ^ a := by
    set b := a / 6 with hb
    have hb1 : 6 * b ≤ a := Nat.mul_div_le a 6
    have hb2 : a < 6 * b + 6 := by omega
    have hb3 : (a : ℝ) ≤ 6 * b + 5 := by exact_mod_cast (by omega : a ≤ 6 * b + 5)
    have h2 : y ≤ (1 + 2 / (l : ℝ)) ^ b := by
      have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 2 / l from le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 2 / l)) b
      refine le_trans ?_ h3
      rw [hy, div_le_iff₀ (by positivity)]
      have h4 : (1 + (b : ℝ) * (2 / l)) * (4 * l) = 4 * l + 8 * b := by field_simp; ring
      rw [h4]
      have h5 : (64 : ℝ) ≤ a := by have := one_le_pow₀ (n := 2) hl; linarith
      linarith
    calc y ^ 6 ≤ ((1 + 2 / (l : ℝ)) ^ b) ^ 6 := pow_le_pow_left₀ hy0.le h2 6
      _ = (1 + 2 / (l : ℝ)) ^ (6 * b) := by rw [← pow_mul, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by have : (0 : ℝ) < 2 / l := by positivity
                                     linarith) hb1
  have h2 : 7680 * (a * (l * l)) ≤ (1 + 2 / (l : ℝ)) ^ a := by
    refine le_trans ?_ h1
    have e : (a : ℝ) = 4 * l * y := by rw [hy]; field_simp
    rw [e]
    have h3 : (16 * (l : ℝ)) ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by positivity) hy1 5
    have h4 : (l : ℝ) ^ 3 ≤ l ^ 5 := pow_le_pow_right₀ hl (by norm_num)
    calc 7680 * (4 * l * y * (l * l)) = 30720 * l ^ 3 * y := by ring
      _ ≤ (16 * (l : ℝ)) ^ 5 * y := by
          refine mul_le_mul_of_nonneg_right ?_ hy0.le
          have h7 : (16 * (l : ℝ)) ^ 5 = 1048576 * l ^ 5 := by ring
          have h8 := pow_pos hl0 3
          linarith
      _ ≤ y ^ 5 * y := mul_le_mul_of_nonneg_right h3 hy0.le
      _ = y ^ 6 := by ring
  have h5 : 0 < (1 + 2 / (l : ℝ)) ^ a := by positivity
  have h6 : 12 * (Fintype.card (Fin (2 * a) × Fin l × Fin l) : ℝ) * ((1 + 2 / (l : ℝ)) ^ a)⁻¹ ≤ 1 / 320 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h5]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  linarith

/-! ## The boxes that pass -/

/-- **`β₀` for one box**: the torus `l` passes at every length `a ≥ 64 l²` for `β ≥ K (2a + l)³³`. -/
theorem pass_explicit : ∃ K : ℝ, 1 ≤ K ∧ ∀ l a : ℕ, 1 ≤ l → 64 * l ^ 2 ≤ a → ∀ β, K * ((2 * a + l : ℕ) : ℝ) ^ 33 ≤ β → Pass β l a := by
  obtain ⟨K, hK, h⟩ := box_explicit (ε := 1 / 20000) (by norm_num) (by norm_num)
  refine ⟨K, hK, fun l a hl ha β hβ => ?_⟩
  have i1 : NeZero l := ⟨by omega⟩
  have ha1 : 1 ≤ a := le_trans (by nlinarith) ha
  have i2 : NeZero a := ⟨by omega⟩
  have i3 : NeZero (2 * a) := ⟨by omega⟩
  have hβ0 : 0 < β := by
    have : (1 : ℝ) ≤ ((2 * a + l : ℕ) : ℝ) ^ 33 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * a + l))
    nlinarith
  have m1 : ∀ μ, side a (2 * a) l μ ≤ 2 * a + l := fun μ => by fin_cases μ <;> (simp [side]; try omega)
  have m2 : ∀ μ, side (2 * a) (2 * a) l μ ≤ 2 * a + l := fun μ => by fin_cases μ <;> simp [side]
  obtain ⟨a1, a2⟩ := h a (2 * a) l (2 * a + l) m1 β hβ
  obtain ⟨b1, -⟩ := h (2 * a) (2 * a) l (2 * a + l) m2 β hβ
  have hp := wave_pure ha
  set N := Fintype.card (BX a (2 * a) l) with hN
  have hN2 : Fintype.card (BX (2 * a) (2 * a) l) = N * 2 := by simp only [hN, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hN2] at b1
  have hw : 0 < wS β ^ N := pow_pos (mul_pos (pow_pos (sqrt_pos.2 hβ0) _) (pow_pos (gam_pos hβ0) _)) N
  have L1 := Lim_pos (t := a) (a := 2 * a) (l := l)
  -- the two limits differ by the purity of the coloured waves
  have hL : Lim (2 * a) (2 * a) l = detB a (2 * a) l ^ 2 / detB (2 * a) (2 * a) l * Lim a (2 * a) l ^ 2 / 2 := by
    have D1 := detB_pos (t := a) (a := 2 * a) (l := l)
    have D2 := detB_pos (t := 2 * a) (a := 2 * a) (l := l)
    unfold Lim
    rw [hN2, ← hN, pow_mul]
    field_simp
  set P := detB a (2 * a) l ^ 2 / detB (2 * a) (2 * a) l
  set L := Lim a (2 * a) l
  rw [hL] at b1
  have z1 : 0 ≤ Z1 l β (2 * a) (2 * a) := by rw [Z1_eq_Zb']; exact integral_nonneg fun _ => (exp_pos _).le
  have z1' : 0 ≤ Z1 l β a (2 * a) := by rw [Z1_eq_Zb']; exact integral_nonneg fun _ => (exp_pos _).le
  obtain ⟨a3, a4⟩ := abs_le.1 a1
  obtain ⟨b3, -⟩ := abs_le.1 b1
  have e1 := Zs_eq (l := l) β (s := 1) (by norm_num) ha1 (2 * a)
  have e2 := Zs_eq (l := l) β (s := 1) (by norm_num) (show 1 ≤ 2 * a by omega) (2 * a)
  rw [one_mul] at e1 e2
  set X₁ := wS β ^ N * Zs l β 1 a (2 * a) with hX₁
  set X₂ := wS β ^ (N * 2) * Zs l β 1 (2 * a) (2 * a) with hX₂
  have hP0 : 0 < P := by linarith
  have x1 : X₁ ≤ (1 + 13 / 20000) * L / 2 := by rw [hX₁, e1]; linarith
  have x1' : 0 < X₁ := by
    have : 0 ≤ wS β ^ N * Z1 l β a (2 * a) := mul_nonneg hw.le z1'
    have : X₁ = (wS β ^ N * Z0 l β a (2 * a) + wS β ^ N * Z1 l β a (2 * a)) / 2 := by rw [hX₁, e1]; ring
    linarith
  have x2 : (1 - 11 / 20000) * (P * L ^ 2 / 2) / 2 ≤ X₂ := by
    have : 0 ≤ wS β ^ (N * 2) * Z1 l β (2 * a) (2 * a) := mul_nonneg (by rw [pow_mul]; positivity) z1
    have : X₂ = (wS β ^ (N * 2) * Z0 l β (2 * a) (2 * a) + wS β ^ (N * 2) * Z1 l β (2 * a) (2 * a)) / 2 := by rw [hX₂, e2]; ring
    linarith
  refine ⟨(mul_pos_iff_of_pos_left hw).1 x1', ?_⟩
  have e3 : Zs l β 1 (2 * a) (2 * a) / Zs l β 1 a (2 * a) ^ 2 = X₂ / X₁ ^ 2 := by
    rw [hX₁, hX₂, pow_mul, mul_pow, mul_div_mul_left _ _ (pow_pos hw 2).ne']
  rw [e3, le_div_iff₀ (pow_pos x1' 2)]
  have x3 : X₁ ^ 2 ≤ ((1 + 13 / 20000) * L / 2) ^ 2 := pow_le_pow_left₀ x1'.le x1 2
  have x4 : (1 - 1 / 320) * L ^ 2 ≤ P * L ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg L)
  have x5 : 0 < L ^ 2 := pow_pos L1 2
  have x6 : ((1 + 13 / 20000) * L / 2) ^ 2 = (1 + 13 / 20000) ^ 2 / 4 * L ^ 2 := by ring
  have x7 : (1 - 11 / 20000) * (P * L ^ 2 / 2) / 2 = (1 - 11 / 20000) / 4 * (P * L ^ 2) := by ring
  rw [x6] at x3
  rw [x7] at x2
  linarith

/-- **The torus `l` passes from `β₀(l) = K l⁶⁶` on**, at every length `2ʲ ≥ 64 l²`, with one `K` for every `l`. -/
theorem pass_growing : ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, 1 ≤ l → ∀ β, K * (l : ℝ) ^ 66 ≤ β → ∀ j, 64 * l ^ 2 ≤ 2 ^ j → Pass β l (2 ^ j) := by
  obtain ⟨K, hK, h⟩ := pass_explicit
  refine ⟨K * 257 ^ 33, one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num)), fun l hl β hβ j hj => ?_⟩
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl2 : 1 ≤ l ^ 2 := Nat.one_le_pow _ _ hl
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  -- the first power of two that is long enough
  have hex : ∃ i, 64 * l ^ 2 ≤ 2 ^ i := ⟨j, hj⟩
  classical
  set i := Nat.find hex with hi
  have h1 : 64 * l ^ 2 ≤ 2 ^ i := Nat.find_spec hex
  have h2 : i ≤ j := Nat.find_min' hex hj
  have h3 : i ≠ 0 := fun h0 => by rw [h0, pow_zero] at h1; omega
  have h4 : 2 ^ (i - 1) < 64 * l ^ 2 := not_le.1 (Nat.find_min hex (by omega))
  have h5 : 2 ^ i < 128 * l ^ 2 := by
    have : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h6 : 2 * 2 ^ i + l ≤ 257 * l ^ 2 := by have : l ≤ l ^ 2 := Nat.le_self_pow (by norm_num) l; omega
  have h7 : Pass β l (2 ^ i) := by
    refine h l (2 ^ i) hl h1 β (le_trans ?_ hβ)
    have h8 : ((2 * 2 ^ i + l : ℕ) : ℝ) ≤ 257 * (l : ℝ) ^ 2 := by exact_mod_cast h6
    calc K * ((2 * 2 ^ i + l : ℕ) : ℝ) ^ 33 ≤ K * (257 * (l : ℝ) ^ 2) ^ 33 := by gcongr
      _ = K * 257 ^ 33 * (l : ℝ) ^ 66 := by rw [mul_pow, ← pow_mul, mul_assoc]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
  have h9 := pass_later hβ0 (show 2 ≤ 2 ^ i by omega) h7 k
  rwa [show 2 ^ (i + k) = 2 ^ k * 2 ^ i by ring]

/-- The same, read from `β`: every torus up to `c β^{1/66}` passes. -/
theorem pass_up_to : ∃ c : ℝ, 0 < c ∧ ∀ β, 0 ≤ β → ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ c * β ^ ((1 : ℝ) / 66) → ∀ j, 64 * l ^ 2 ≤ 2 ^ j → Pass β l (2 ^ j) := by
  obtain ⟨K, hK, h⟩ := pass_growing
  have hK0 : 0 < K := by linarith
  refine ⟨(K⁻¹) ^ ((1 : ℝ) / 66), by positivity, fun β hβ l hl hle j hj => h l hl β ?_ j hj⟩
  have e : ∀ x : ℝ, 0 ≤ x → (x ^ ((1 : ℝ) / 66)) ^ 66 = x := fun x hx => by rw [← rpow_natCast, ← rpow_mul hx]; norm_num
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg l) hle 66
  rw [mul_pow, e _ (by positivity), e _ hβ] at h1
  calc K * (l : ℝ) ^ 66 ≤ K * (K⁻¹ * β) := mul_le_mul_of_nonneg_left h1 hK0.le
    _ = β := by field_simp

/-! ## The steps -/

/-- **The steps from `l` to `2l` hold up to a power of `β`.** -/
theorem steps_growing : ∃ K : ℝ, 1 ≤ K ∧ ∀ (β : ℝ) (i j : ℕ), K * ((2 ^ (i + 1) : ℕ) : ℝ) ^ 66 ≤ β → 64 * (2 ^ (i + 1)) ^ 2 ≤ 2 ^ j → Step β (2 ^ j) (2 ^ i) := by
  obtain ⟨K, hK, h⟩ := pass_growing
  refine ⟨K, hK, fun β i j hβ hj _ => ?_⟩
  have := h (2 ^ (i + 1)) Nat.one_le_two_pow β hβ j hj
  rwa [pow_succ, mul_comm] at this

/-- With the late steps every box passes. -/
theorem all_pass : ∃ K : ℝ, 1 ≤ K ∧ ∀ β, K ≤ β → ∀ j, (∀ i, K * ((2 ^ i : ℕ) : ℝ) ^ 66 ≤ β → 64 * (2 ^ i) ^ 2 ≤ 2 ^ j) → (∀ i, i ≤ j → β < K * ((2 ^ (i + 1) : ℕ) : ℝ) ^ 66 → Step β (2 ^ j) (2 ^ i)) →
    ∀ i, i ≤ j + 1 → Pass β (2 ^ i) (2 ^ j) := by
  obtain ⟨K, hK, h⟩ := pass_growing
  refine ⟨K, hK, fun β hβ j hlen hs i => ?_⟩
  induction i with
  | zero =>
    intro _
    have h0 : K * ((2 ^ 0 : ℕ) : ℝ) ^ 66 ≤ β := by simpa using hβ
    exact h (2 ^ 0) (by norm_num) β h0 j (hlen 0 h0)
  | succ i ih =>
    intro hi
    by_cases h1 : K * ((2 ^ (i + 1) : ℕ) : ℝ) ^ 66 ≤ β
    · exact h (2 ^ (i + 1)) Nat.one_le_two_pow β h1 j (hlen _ h1)
    · have := hs i (by omega) (not_le.1 h1) (ih (by omega))
      rwa [pow_succ, mul_comm]

/-- **The gap from the late steps alone**: those with `2l > (β/K)^{1/66}`, at a length `2ʲ` that is at least `64` times the square of each earlier `l`, and the price of the last unit of flux. -/
theorem gap_of_late_steps : ∃ K : ℝ, 1 ≤ K ∧ ∀ β, K ≤ β → ∀ j, 1 ≤ j → (∀ i, K * ((2 ^ i : ℕ) : ℝ) ^ 66 ≤ β → 64 * (2 ^ i) ^ 2 ≤ 2 ^ j) →
    (∀ i, i ≤ j → β < K * ((2 ^ (i + 1) : ℕ) : ℝ) ^ 66 → Step β (2 ^ j) (2 ^ i)) → price β (2 ^ j) ≤ 1 / 400 → boxDefect 2 β (2 ^ j) ≤ 23 / 2000 ∧ UniformGap 2 β := by
  obtain ⟨K, hK, h⟩ := all_pass
  refine ⟨K, hK, fun β hβ j hj hlen hs hv => ?_⟩
  have h3 := h β hβ j hlen hs (j + 1) le_rfl
  rw [pow_succ, mul_comm] at h3
  have ha : 2 ≤ 2 ^ j := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have h4 := box_of_pass (by linarith) ha h3 hv
  exact ⟨h4, uniformGap_of_box (by linarith) ha (h4.trans_lt (by norm_num))⟩

/-- **What is left of the doubling step along a spacing `ε(β)`**: the steps with `β < K (2l)⁶⁶`, and the price. -/
def LateStep (K : ℝ) (ε : ℝ → ℝ) : Prop :=
  ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ᶠ β in atTop, ∃ j : ℕ, 4 ≤ j ∧ ε β * (2 ^ j : ℕ) ≤ ℓ ∧ (∀ i, K * ((2 ^ i : ℕ) : ℝ) ^ 66 ≤ β → 64 * (2 ^ i) ^ 2 ≤ 2 ^ j) ∧
    (∀ i, i ≤ j → β < K * ((2 ^ (i + 1) : ℕ) : ℝ) ^ 66 → Step β (2 ^ j) (2 ^ i)) ∧ price β (2 ^ j) ≤ 1 / 400

/-- The late steps give all of them. -/
theorem doublingStep_of_late : ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ → ℝ, LateStep K ε → DoublingStep ε := by
  obtain ⟨K, hK, h⟩ := all_pass
  refine ⟨K, hK, fun ε ⟨ℓ, hℓ, hε⟩ => ⟨ℓ, hℓ, ?_⟩⟩
  filter_upwards [hε, eventually_ge_atTop K] with β ⟨j, hj, h1, hlen, hs, hv⟩ hβ
  refine ⟨j, hj, h1, fun i hi _ => ?_, hv⟩
  have := h β hβ j hlen hs (i + 1) (by omega)
  rwa [pow_succ, mul_comm] at this

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.box_explicit
#print axioms RH.TwistedTorus.pass_explicit
#print axioms RH.TwistedTorus.pass_growing
#print axioms RH.TwistedTorus.pass_up_to
#print axioms RH.TwistedTorus.steps_growing
#print axioms RH.TwistedTorus.gap_of_late_steps
#print axioms RH.TwistedTorus.doublingStep_of_late
