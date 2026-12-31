import Vendor.Whole.Dec31.BetterGauge.Wave

/-!
# The lowest wave of the twisted box near the flat field: one wave up to a sign, and its two orders

The box `t × a × l × l`, `t, a, l ≤ m`, with one unit of flux through `l × l`. `H` is the largest `|u_μ − 1|`, `L = 1 + log 1024 m²`.

* **`near_const`**: if `2048 m L H ≤ 1` a lowest wave is within a quarter of its size of a real constant.
* **`low_unique`**: then two lowest waves of the same field are equal up to a sign. So `ψ/|ψ|` is a frame that turns with the field, up to one sign for the whole box.
* `exists_omega`, `omega_le`: the first order `ω`, `Lap ω = −div h`, `|ω| ≤ 256 m H`, `|∇ω| ≤ 32 L H`.
* **`low_second`**: if `20000 m² H ≤ 1` and `K` bounds `H`, `|ω|` and `|∇ω|`, then with the right sign the frame `Γ = ±ψ/|ψ|` has `|Γ − 1| ≤ 4 K` and **`|Lap (Im Γ) + div h| ≤ 177 K²`** at every site: the second order is local, with no power of the box in front.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.BetterGauge

open Real StatementsV3 RH.TwistedTorus Finset
open scoped Quaternion

variable {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l]

/-! ## Real constants -/

section constants

variable {X : Type} [Fintype X] (B : Bg X)

/-- A real constant. -/
def cst (c : ℝ) : QS X := fun _ => (c : ℍ[ℝ])

theorem TL_cst (μ : Fin 4) (c : ℝ) : B.TL μ (cst c) = cst c := by
  funext x
  show qu (B.b μ x) * (c : ℍ[ℝ]) * star (qu (B.b μ x)) = (c : ℍ[ℝ])
  rw [← Quaternion.coe_commutes, mul_assoc, Bg.qu_mul_star, mul_one]

theorem TL'_cst (μ : Fin 4) (c : ℝ) : B.TL' μ (cst c) = cst c := by
  conv_lhs => rw [← TL_cst B μ c]
  exact B.TL'_TL μ _

theorem Lap_cst (c : ℝ) : B.Lap (cst c) = 0 := by
  rw [B.Lap_apply]
  refine sum_eq_zero fun μ _ => ?_
  rw [TL_cst, TL'_cst, two_smul]; abel

theorem cst_one : (cst 1 : QS X) = 1 := by funext x; exact Quaternion.coe_one

/-- The mean of the real part. -/
def mean (f : QS X) : ℝ := (∑ x, (f x).re) / Fintype.card X

end constants

theorem cen_sub_mean (f : QS (BX t a l)) : Cen (f - cst (mean f)) := by
  have hX : (0 : ℝ) < Fintype.card (BX t a l) := by exact_mod_cast Fintype.card_pos
  have h : ∀ x, ((f - cst (mean f) : QS (BX t a l)) x).re = (f x).re - mean f := fun x => by
    show (f x - (mean f : ℍ[ℝ])).re = _
    rw [Quaternion.re_sub, Quaternion.re_coe]
  unfold Cen
  rw [sum_congr rfl fun x _ => h x, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean, mul_div_cancel₀ _ hX.ne', sub_self]

/-! ## Near a constant -/

section near

variable {m : ℕ} {u : Lk (BX t a l)} {H lam : ℝ}

/-- **A wave of small energy in a field near `1` is near a real constant.** -/
theorem near_const (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (h0 : 0 ≤ H) (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) (hs : 2048 * m * (1 + log (1024 * m ^ 2)) * H ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 4 * H ^ 2)
    {ψ : QS (BX t a l)} (h : LapU (bg t a l) u ψ = lam • ψ) : ‖ψ - cst (mean ψ)‖ ≤ 1 / 4 * ‖ψ‖ := by
  have hm : 1 ≤ m := le_trans (NeZero.pos l) hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 ≤ log (1024 * (m : ℝ) ^ 2) := log_nonneg (by nlinarith)
  set L := 1 + log (1024 * (m : ℝ) ^ 2) with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  set P := ‖ψ‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  set G : Fin 4 → QS (BX t a l) := fun μ => ψ - (bg t a l).TL μ ψ with hG
  set D := ‖G‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hsrc := Lap_source (bg t a l) h
  have hA := srcA_le (bg t a l) h0 hH hl0 hl1 (ψ := ψ) (D := D) fun μ => norm_le_pi_norm G μ
  have hB := srcB_le (bg t a l) h0 hH ψ
  rw [← hP] at hA hB
  have e1 : (m : ℝ) * L * H ≤ 1 / 2048 := by linarith
  have e2 : (m : ℝ) * H ≤ m * L * H := by
    have : (m : ℝ) * H * 1 ≤ m * H * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
    linarith
  have hD1 : D ≤ 64 * m * (8 * H ^ 2 * P + 4 * H * D) + 8 * L * (4 * (H * P)) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
    refine (cen_grad ht ha hl μ hsrc).trans (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) (mul_le_mul_of_nonneg_left hB (by positivity)))
  have hHP : 0 ≤ H * P := by positivity
  have hD2 : D ≤ 37 * (L * H * P) := by
    have a1 : (m : ℝ) * H * (H * P) ≤ 1 / 2048 * (H * P) := mul_le_mul_of_nonneg_right (e2.trans e1) hHP
    have a2 : (m : ℝ) * H * D ≤ 1 / 2048 * D := mul_le_mul_of_nonneg_right (e2.trans e1) hD0
    have a3 : 1 * (H * P) ≤ L * (H * P) := mul_le_mul_of_nonneg_right hL1 hHP
    nlinarith
  have hLap : (bg t a l).Lap (ψ - cst (mean ψ)) = srcA (bg t a l) u lam ψ + ∑ μ, (srcB (bg t a l) u ψ μ - (bg t a l).TL μ (srcB (bg t a l) u ψ μ)) := by
    rw [map_sub, Lap_cst, sub_zero]; exact hsrc
  refine (cen_mix ht ha hl (cen_sub_mean ψ) hLap).trans ?_
  have b1 : 256 * (m : ℝ) ^ 2 * ‖srcA (bg t a l) u lam ψ‖ ≤ 256 * m ^ 2 * (8 * H ^ 2 * P + 4 * H * (37 * (L * H * P))) := by
    refine mul_le_mul_of_nonneg_left (hA.trans ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ 4 * H)
    linarith
  have b2 : 64 * (m : ℝ) * ∑ μ, ‖srcB (bg t a l) u ψ μ‖ ≤ 64 * m * (4 * (H * P)) := mul_le_mul_of_nonneg_left hB (by positivity)
  set e := (m : ℝ) * H with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 / 2048 := e2.trans e1
  have c1 : e * e ≤ 1 / 2048 * (1 / 2048) := mul_le_mul he1 he1 he0 (by norm_num)
  have c2 : e * (m * L * H) ≤ 1 / 2048 * (1 / 2048) := mul_le_mul he1 e1 (by positivity) (by norm_num)
  have d1 : 256 * (m : ℝ) ^ 2 * (8 * H ^ 2 * P + 4 * H * (37 * (L * H * P))) = 2048 * (e * e) * P + 37888 * (e * (m * L * H)) * P := by rw [he]; ring
  have d2 : 64 * (m : ℝ) * (4 * (H * P)) = 256 * e * P := by rw [he]; ring
  have d3 := mul_le_mul_of_nonneg_right c1 hP0
  have d4 := mul_le_mul_of_nonneg_right c2 hP0
  have d5 := mul_le_mul_of_nonneg_right he1 hP0
  nlinarith

/-- With mean zero there is no such wave. -/
theorem zero_of_mean (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (h0 : 0 ≤ H) (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) (hs : 2048 * m * (1 + log (1024 * m ^ 2)) * H ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 4 * H ^ 2)
    {ψ : QS (BX t a l)} (h : LapU (bg t a l) u ψ = lam • ψ) (hc : mean ψ = 0) : ψ = 0 := by
  have h1 := near_const ht ha hl h0 hH hs hl0 hl1 h
  have h2 : (cst 0 : QS (BX t a l)) = 0 := by funext x; exact Quaternion.coe_zero
  rw [hc, h2, sub_zero] at h1
  exact norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg ψ]) (norm_nonneg _))

theorem waveE_nonneg {X : Type} [Fintype X] (B : Bg X) (u : Lk X) (ψ : QS X) : 0 ≤ waveE B u ψ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem low_ne {ψ : QS (BX t a l)} (h : size ψ = Fintype.card (BX t a l)) : ψ ≠ 0 := fun h0 => by
  have hX : (0 : ℝ) < Fintype.card (BX t a l) := by exact_mod_cast Fintype.card_pos
  have h1 : size (0 : QS (BX t a l)) = 0 := sum_eq_zero fun x _ => by rw [Pi.zero_apply, norm_zero]; norm_num
  rw [h0, h1] at h; exact hX.ne h

/-- **Near the flat field the lowest wave is one wave up to a sign.** -/
theorem low_unique (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (h0 : 0 ≤ H) (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) (hs : 2048 * m * (1 + log (1024 * m ^ 2)) * H ≤ 1)
    {ψ χ : QS (BX t a l)} (h : IsLow (bg t a l) u ψ) (h' : IsLow (bg t a l) u χ) : χ = ψ ∨ χ = -ψ := by
  have hX : (0 : ℝ) < Fintype.card (BX t a l) := by exact_mod_cast Fintype.card_pos
  have hE : waveE (bg t a l) u χ = waveE (bg t a l) u ψ := le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)
  have e1 := low_eq h
  have e2 := low_eq h'
  rw [hE] at e2
  have hl0 : 0 ≤ waveE (bg t a l) u ψ / Fintype.card (BX t a l) := div_nonneg (waveE_nonneg _ _ _) hX.le
  have hl1 := low_le h hH
  set lam := waveE (bg t a l) u ψ / Fintype.card (BX t a l)
  have hc : mean ψ ≠ 0 := fun hc => low_ne h.1 (zero_of_mean ht ha hl h0 hH hs hl0 hl1 e1 hc)
  have e3 : LapU (bg t a l) u (mean ψ • χ - mean χ • ψ) = lam • (mean ψ • χ - mean χ • ψ) := by
    rw [map_sub, map_smul, map_smul, e1, e2, smul_sub, smul_comm lam, smul_comm lam]
  have e4 : mean (mean ψ • χ - mean χ • ψ) = 0 := by
    have h1 : ∀ x, ((mean ψ • χ - mean χ • ψ : QS (BX t a l)) x).re = mean ψ * (χ x).re - mean χ * (ψ x).re := fun x => by
      show (mean ψ • χ x - mean χ • ψ x).re = _
      rw [Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_smul]; rfl
    show (∑ x, ((mean ψ • χ - mean χ • ψ : QS (BX t a l)) x).re) / _ = 0
    rw [sum_congr rfl fun x _ => h1 x, sum_sub_distrib, ← mul_sum, ← mul_sum]
    unfold mean; ring
  have e5 := sub_eq_zero.1 (zero_of_mean ht ha hl h0 hH hs hl0 hl1 e3 e4)
  have e6 : χ = (mean χ / mean ψ) • ψ := by
    rw [div_eq_inv_mul, ← smul_smul, ← e5, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have e7 : (mean χ / mean ψ) ^ 2 = 1 := by
    have h1 := h'.1
    have h2 := h.1
    rw [e6, size_ip, map_smul, map_smul, LinearMap.smul_apply, ← size_ip, h2, smul_eq_mul, smul_eq_mul] at h1
    have h3 : (mean χ / mean ψ) ^ 2 * (Fintype.card (BX t a l) : ℝ) = 1 * Fintype.card (BX t a l) := by linarith
    exact mul_right_cancel₀ hX.ne' h3
  rcases sq_eq_one_iff.1 e7 with h8 | h8 <;> rw [h8] at e6
  · exact Or.inl (by rw [e6, one_smul])
  · exact Or.inr (by rw [e6, neg_one_smul])

end near

/-! ## The first order -/

section first

variable {m : ℕ}

/-- **Every imaginary source has an imaginary solution**, because of the twist. -/
theorem exists_omega {s : QS (BX t a l)} (hs : ∀ x, (s x).re = 0) : ∃ ω : QS (BX t a l), (∀ x, (ω x).re = 0) ∧ (bg t a l).Lap ω = s := by
  set B := bg t a l with hB
  have hre : ∀ (f : QS (BX t a l)) x, (B.L0 f x).re = (f x).re := fun f x => by
    rw [B.L0_apply]
    show (-(B.Lap (fun y => (f y).im) x) + (((f x).re : ℝ) : ℍ[ℝ])).re = _
    rw [Quaternion.re_add, Quaternion.re_neg, B.Lap_re (fun y => Quaternion.re_im _), Quaternion.re_coe, neg_zero, zero_add]
  have him : ∀ f : QS (BX t a l), (∀ x, (f x).re = 0) → B.L0 f = -B.Lap f := fun f hf => by
    have e : (fun y => (f y).im) = f := by
      funext y; have := Quaternion.re_add_im (f y); rwa [hf y, Quaternion.coe_zero, zero_add] at this
    rw [B.L0_apply, e]; funext x; rw [hf x, Quaternion.coe_zero, add_zero]; rfl
  have hinj : Function.Injective B.L0 := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    have h1 : ∀ x, (f x).re = 0 := fun x => by rw [← hre, hf]; rfl
    have h2 : B.Lap f = 0 := by rw [← neg_eq_zero, ← him f h1, hf]
    have h3 := kernel_sup h1
    rw [← hB, h2, norm_zero, mul_zero] at h3
    exact norm_eq_zero.1 (le_antisymm h3 (norm_nonneg _))
  obtain ⟨ω, hω⟩ := (LinearMap.injective_iff_surjective (f := (B.L0 : QS (BX t a l) →ₗ[ℝ] QS (BX t a l)))).1 hinj (-s)
  have hω' : B.L0 ω = -s := hω
  have h1 : ∀ x, (ω x).re = 0 := fun x => by
    rw [← hre, hω']; show (-(s x)).re = 0; rw [Quaternion.re_neg, hs, neg_zero]
  exact ⟨ω, h1, by rw [← neg_inj, ← him ω h1, hω']⟩

theorem im_cen {f : QS (BX t a l)} (hf : ∀ x, (f x).re = 0) : Cen f := sum_eq_zero fun x _ => hf x

/-- The size of the first order: `|ω| ≤ 256 m H`, `|∇ω| ≤ 32 L H`. -/
theorem omega_le (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) {u : Lk (BX t a l)} {H : ℝ} (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) {ω : QS (BX t a l)} (h0 : ∀ x, (ω x).re = 0)
    (h : (bg t a l).Lap ω = -(bg t a l).gf (Bg.quL u)) : ‖ω‖ ≤ 256 * m * H ∧ ∀ μ, ‖ω - (bg t a l).TL μ ω‖ ≤ 32 * (1 + log (1024 * m ^ 2)) * H := by
  have hm : 1 ≤ m := le_trans (NeZero.pos l) hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 ≤ log (1024 * (m : ℝ) ^ 2) := log_nonneg (by nlinarith)
  set β : Fin 4 → QS (BX t a l) := fun μ => -(bg t a l).TL' μ (Bg.aL μ (Bg.quL u)) with hβ
  have h1 : (bg t a l).Lap ω = 0 + ∑ μ, (β μ - (bg t a l).TL μ (β μ)) := by
    rw [h, Bg.gf_apply, zero_add, ← sum_neg_distrib]
    refine sum_congr rfl fun μ _ => ?_
    rw [hβ]; simp only [map_neg, Bg.TL_TL']; abel
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH (0, 0, 0, 0) 0)
  have h2 : ∑ μ, ‖β μ‖ ≤ 4 * H := by
    refine (sum_le_card_nsmul _ _ H fun μ _ => ?_).trans (le_of_eq ?_)
    · rw [hβ]; simp only [norm_neg]
      refine (TL'_le _ μ _).trans ((pi_norm_le_iff_of_nonneg hH0).2 fun x => ?_)
      refine le_trans ?_ (hH x μ)
      have e : Bg.aL μ (Bg.quL u) x = (qu (u x μ) - 1).im := by rw [Quaternion.im_sub, Quaternion.im_one, sub_zero]; rfl
      rw [e]; exact (im_le _).1
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  constructor
  · have h3 := cen_mix ht ha hl (im_cen h0) h1
    rw [norm_zero, mul_zero, zero_add] at h3
    exact h3.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring)))
  · intro μ
    have h3 := cen_grad ht ha hl μ h1
    rw [norm_zero, mul_zero, zero_add] at h3
    exact h3.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring)))

end first

/-! ## The second order is local -/

section second

variable {m : ℕ} {u : Lk (BX t a l)} {H lam K : ℝ}

/-- The real part of a link near `1` is of the second order. -/
theorem lh_re (u : Lk (BX t a l)) (μ : Fin 4) (x : BX t a l) : (lh u μ x).re = -(‖lh u μ x‖ ^ 2 / 2) := by
  have h1 := norm_sq_im (qu (u x μ) - 1)
  have h2 := norm_sq_im (qu (u x μ))
  rw [norm_qu] at h2
  rw [Quaternion.re_sub, Quaternion.im_sub, Quaternion.im_one, Quaternion.re_one, sub_zero] at h1
  show (qu (u x μ) - 1).re = -(‖qu (u x μ) - 1‖ ^ 2 / 2)
  rw [h1, Quaternion.re_sub, Quaternion.re_one]; linarith

/-- What the first order leaves of the difference of the links: their real parts. -/
theorem first_source (u : Lk (BX t a l)) : ∑ μ, (lh u μ - (bg t a l).TL' μ (lh u μ)) + (bg t a l).gf (Bg.quL u) =
    ∑ μ, ((fun x => ((lh u μ x).re : ℍ[ℝ])) - (bg t a l).TL' μ fun x => ((lh u μ x).re : ℍ[ℝ])) := by
  rw [Bg.gf_apply, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ => ?_
  have e : lh u μ = (fun x => ((lh u μ x).re : ℍ[ℝ])) + Bg.aL μ (Bg.quL u) := by
    funext x
    have e1 : Bg.aL μ (Bg.quL u) x = (lh u μ x).im := by
      show (qu (u x μ)).im = (qu (u x μ) - 1).im
      rw [Quaternion.im_sub, Quaternion.im_one, sub_zero]
    rw [Pi.add_apply, e1]; exact (Quaternion.re_add_im _).symm
  set r : QS (BX t a l) := fun x => ((lh u μ x).re : ℍ[ℝ])
  rw [e, map_add]; abel

/-- **The equation of the lowest wave `1 + φ`, with a remainder that is local**: each term of the second order is a product of two of `h`, `φ`, `∇φ` at neighbouring sites. -/
theorem second_source (h0 : 0 ≤ H) (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 4 * H ^ 2) {φ : QS (BX t a l)} (hφ : ‖φ‖ ≤ 1 / 3) (h : LapU (bg t a l) u (cst 1 + φ) = lam • (cst 1 + φ))
    {D : ℝ} (hD : ∀ μ, ‖φ - (bg t a l).TL μ φ‖ ≤ D) : ‖(bg t a l).Lap φ + (bg t a l).gf (Bg.quL u)‖ ≤ 15 * H ^ 2 + 4 * H * D + 8 * H * ‖φ‖ := by
  set B := bg t a l with hB
  have hsrc := Lap_source B h
  rw [map_add, Lap_cst, zero_add] at hsrc
  have hn : ‖cst 1 + φ‖ ≤ 4 / 3 := by
    refine (norm_add_le _ _).trans ?_
    have : ‖(cst 1 : QS (BX t a l))‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => by show ‖((1 : ℝ) : ℍ[ℝ])‖ ≤ 1; rw [Quaternion.coe_one, norm_one]
    linarith
  have hA := srcA_le B h0 hH hl0 hl1 (ψ := cst 1 + φ) (D := D) fun μ => by
    rw [map_add, TL_cst, add_sub_add_left_eq_sub]; exact hD μ
  have hBt : ∀ μ, srcB B u (cst 1 + φ) μ - B.TL μ (srcB B u (cst 1 + φ) μ) = (lh u μ - B.TL' μ (lh u μ)) + (lm (lh u μ) φ - B.TL' μ (lm (lh u μ) φ)) := fun μ => by
    have e1 : lm (lh u μ) (cst 1) = lh u μ := by funext x; show lh u μ x * ((1 : ℝ) : ℍ[ℝ]) = _; rw [Quaternion.coe_one, mul_one]
    unfold srcB
    rw [map_neg, B.TL_TL', map_add, e1, map_add]; abel
  simp only [hBt] at hsrc
  rw [sum_add_distrib] at hsrc
  have e : B.Lap φ + B.gf (Bg.quL u) = srcA B u lam (cst 1 + φ) + ∑ μ, ((fun x => ((lh u μ x).re : ℍ[ℝ])) - B.TL' μ fun x => ((lh u μ x).re : ℍ[ℝ])) + ∑ μ, (lm (lh u μ) φ - B.TL' μ (lm (lh u μ) φ)) := by
    rw [hsrc, ← first_source]; abel
  rw [e]
  have b1 := sum_four_le (F := fun μ => (fun x => ((lh u μ x).re : ℍ[ℝ])) - B.TL' μ fun x => ((lh u μ x).re : ℍ[ℝ])) (M := H ^ 2) fun μ => by
    have c1 : ‖(fun x => ((lh u μ x).re : ℍ[ℝ]) : QS (BX t a l))‖ ≤ H ^ 2 / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => by
      rw [Quaternion.norm_coe, Real.norm_eq_abs, lh_re, abs_neg, abs_of_nonneg (by positivity)]
      have := pow_le_pow_left₀ (norm_nonneg _) (hH x μ) 2
      show ‖qu (u x μ) - 1‖ ^ 2 / 2 ≤ _
      linarith
    refine (norm_sub_le _ _).trans ?_
    linarith [TL'_le B μ (fun x => ((lh u μ x).re : ℍ[ℝ]))]
  have b2 := sum_four_le (F := fun μ => lm (lh u μ) φ - B.TL' μ (lm (lh u μ) φ)) (M := 2 * (H * ‖φ‖)) fun μ => by
    have c1 : ‖lm (lh u μ) φ‖ ≤ H * ‖φ‖ := lm_le h0 fun x => hH x μ
    refine (norm_sub_le _ _).trans ?_
    linarith [TL'_le B μ (lm (lh u μ) φ)]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hA b1)) b2).trans ?_)
  have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 8 * H ^ 2)
  nlinarith [sq_nonneg H]

/-- **The lowest wave to the first order, with the second order bounded by the fields nearby.** -/
theorem wave_second (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (h0 : 0 ≤ H) (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) (hs : 20000 * m ^ 2 * H ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 4 * H ^ 2)
    {φ : QS (BX t a l)} (hc : Cen φ) (hφ : ‖φ‖ ≤ 1 / 3) (h : LapU (bg t a l) u (cst 1 + φ) = lam • (cst 1 + φ)) {ω : QS (BX t a l)} (hω0 : ∀ x, (ω x).re = 0)
    (hω : (bg t a l).Lap ω = -(bg t a l).gf (Bg.quL u)) (hK : H ≤ K) (hK1 : ‖ω‖ ≤ K) (hK2 : ∀ μ, ‖ω - (bg t a l).TL μ ω‖ ≤ K) :
    ‖φ‖ ≤ 3 / 2 * K ∧ (∀ μ, ‖φ - (bg t a l).TL μ φ‖ ≤ 3 / 2 * K) ∧ ‖(bg t a l).Lap φ + (bg t a l).gf (Bg.quL u)‖ ≤ 33 * H * K := by
  have hm : 1 ≤ m := le_trans (NeZero.pos l) hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK0 : 0 ≤ K := h0.trans hK
  set G : Fin 4 → QS (BX t a l) := fun μ => φ - (bg t a l).TL μ φ with hG
  set F := max ‖φ‖ ‖G‖ with hF
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (le_max_left _ _)
  have h1 := second_source h0 hH hl0 hl1 hφ h (D := ‖G‖) fun μ => norm_le_pi_norm G μ
  set E := (bg t a l).Lap φ + (bg t a l).gf (Bg.quL u) with hE
  have h2 : ‖E‖ ≤ 15 * H ^ 2 + 12 * (H * F) := by
    have a1 := mul_le_mul_of_nonneg_left (le_max_left ‖φ‖ ‖G‖) h0
    have a2 := mul_le_mul_of_nonneg_left (le_max_right ‖φ‖ ‖G‖) h0
    rw [← hF] at a1 a2; linarith
  have hd : (bg t a l).Lap (φ - ω) = E + ∑ μ : Fin 4, ((0 : QS (BX t a l)) - (bg t a l).TL μ 0) := by
    simp only [map_zero, sub_zero, sum_const_zero, add_zero]
    rw [map_sub, hω, sub_neg_eq_add]
  have hcd : Cen (φ - ω) := by
    have e : ∀ x, ((φ - ω) x).re = (φ x).re := fun x => by
      show (φ x - ω x).re = _
      rw [Quaternion.re_sub, hω0, sub_zero]
    unfold Cen
    rw [sum_congr rfl fun x _ => e x]; exact hc
  have hz : ∑ _μ : Fin 4, ‖(0 : QS (BX t a l))‖ = 0 := by simp
  have h3 : ‖φ - ω‖ ≤ 256 * m ^ 2 * ‖E‖ := by
    have := cen_mix ht ha hl (β := fun _ => 0) hcd hd
    rwa [hz, mul_zero, add_zero] at this
  have h4 : ∀ μ, ‖(φ - ω) - (bg t a l).TL μ (φ - ω)‖ ≤ 256 * m ^ 2 * ‖E‖ := fun μ => by
    have := cen_grad ht ha hl (β := fun _ => 0) μ hd
    rw [hz, mul_zero, add_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith
  have h5 : F ≤ K + 256 * m ^ 2 * ‖E‖ := by
    refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_)
    · have e : φ = ω + (φ - ω) := by abel
      rw [e]; exact (norm_add_le _ _).trans (add_le_add hK1 h3)
    · have e : G μ = (ω - (bg t a l).TL μ ω) + ((φ - ω) - (bg t a l).TL μ (φ - ω)) := by
        show φ - (bg t a l).TL μ φ = _
        rw [map_sub]; abel
      rw [e]; exact (norm_add_le _ _).trans (add_le_add (hK2 μ) (h4 μ))
  have h6 : F ≤ 3 / 2 * K := by
    have a1 : 256 * (m : ℝ) ^ 2 * ‖E‖ ≤ 256 * m ^ 2 * (15 * H ^ 2 + 12 * (H * F)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have a2 : (m : ℝ) ^ 2 * H ≤ 1 / 20000 := by linarith
    have a3 := mul_le_mul_of_nonneg_right a2 h0
    have a4 := mul_le_mul_of_nonneg_right a2 hF0
    nlinarith
  refine ⟨(le_max_left _ _).trans h6, fun μ => (norm_le_pi_norm G μ).trans ((le_max_right _ _).trans h6), h2.trans ?_⟩
  have a1 := mul_le_mul_of_nonneg_left h6 h0
  have a2 := mul_le_mul_of_nonneg_left hK h0
  nlinarith

end second

/-! ## The frame -/

section frame

variable {m : ℕ} {u : Lk (BX t a l)} {H K : ℝ}

theorem TL'_im {X : Type} [Fintype X] (B : Bg X) (μ : Fin 4) (f : QS X) : B.TL' μ (fun x => (f x).im) = fun x => (B.TL' μ f x).im := by
  have h := B.TL_im μ (B.TL' μ f)
  rw [B.TL_TL'] at h
  rw [← h, B.TL'_TL]

/-- The wave operator and the imaginary part. -/
theorem Lap_im {X : Type} [Fintype X] (B : Bg X) (f : QS X) : B.Lap (fun x => (f x).im) = fun x => (B.Lap f x).im := by
  funext x
  rw [B.Lap_apply, B.Lap_apply, Finset.sum_apply, Finset.sum_apply]
  have e : (∑ μ, ((2 : ℝ) • f - B.TL μ f - B.TL' μ f) x).im = ∑ μ, (((2 : ℝ) • f - B.TL μ f - B.TL' μ f) x).im := map_sum imL _ _
  rw [e]
  refine sum_congr rfl fun μ _ => ?_
  rw [B.TL_im, TL'_im]
  show (2 : ℝ) • (f x).im - (B.TL μ f x).im - (B.TL' μ f x).im = ((2 : ℝ) • f x - B.TL μ f x - B.TL' μ f x).im
  rw [Quaternion.im_sub, Quaternion.im_sub, Quaternion.im_smul]

theorem Lap_le {X : Type} [Fintype X] (B : Bg X) (f : QS X) : ‖B.Lap f‖ ≤ 16 * ‖f‖ := by
  rw [B.Lap_apply]
  refine (sum_four_le (M := 4 * ‖f‖) fun μ => ?_).trans (le_of_eq (by ring))
  have h1 : ‖(2 : ℝ) • f‖ = 2 * ‖f‖ := by rw [norm_smul]; norm_num
  have h2 := norm_sub_le ((2 : ℝ) • f - B.TL μ f) (B.TL' μ f)
  have h3 := norm_sub_le ((2 : ℝ) • f) (B.TL μ f)
  linarith [TL_le B μ f, TL'_le B μ f]

/-- The second condition on the links contains the first. -/
theorem small_of (hm : 1 ≤ m) (h0 : 0 ≤ H) (hs : 20000 * m ^ 2 * H ≤ 1) : 2048 * m * (1 + log (1024 * m ^ 2)) * H ≤ 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : log (1024 * (m : ℝ) ^ 2) ≤ 7 * m := by
    rw [log_mul (by norm_num) (by positivity), log_pow, show (1024 : ℝ) = 2 ^ 10 by norm_num, log_pow]
    have h2 := log_two_lt_d9
    have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < m by linarith)
    push_cast; nlinarith
  have h4 : 2048 * (m : ℝ) * (1 + log (1024 * m ^ 2)) ≤ 20000 * m ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right h4 h0).trans hs

/-- **A lowest wave is a real number times `1 + φ`**, `φ` small and its real part of mean zero. -/
theorem low_split (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (h0 : 0 ≤ H) (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) (hs : 2048 * m * (1 + log (1024 * m ^ 2)) * H ≤ 1)
    {ψ : QS (BX t a l)} (h : IsLow (bg t a l) u ψ) : ∃ (c : ℝ) (φ : QS (BX t a l)), c ≠ 0 ∧ ψ = c • (cst 1 + φ) ∧ Cen φ ∧ ‖φ‖ ≤ 1 / 3 := by
  have hX : (0 : ℝ) < Fintype.card (BX t a l) := by exact_mod_cast Fintype.card_pos
  have hl0 : 0 ≤ waveE (bg t a l) u ψ / Fintype.card (BX t a l) := div_nonneg (waveE_nonneg _ _ _) hX.le
  have e1 := low_eq h
  have hl1 := low_le h hH
  have hc : mean ψ ≠ 0 := fun hc => low_ne h.1 (zero_of_mean ht ha hl h0 hH hs hl0 hl1 e1 hc)
  have h1 := near_const ht ha hl h0 hH hs hl0 hl1 e1
  set c := mean ψ with hcd
  have hc' : 0 < |c| := abs_pos.2 hc
  have h2 : ‖(cst c : QS (BX t a l))‖ ≤ |c| := (pi_norm_le_iff_of_nonneg hc'.le).2 fun x => by show ‖(c : ℍ[ℝ])‖ ≤ _; rw [Quaternion.norm_coe, Real.norm_eq_abs]
  have h3 : ‖ψ‖ ≤ ‖ψ - cst c‖ + ‖(cst c : QS (BX t a l))‖ := by
    have := norm_add_le (ψ - cst c) (cst c); rwa [sub_add_cancel] at this
  refine ⟨c, c⁻¹ • (ψ - cst c), hc, ?_, ?_, ?_⟩
  · have e : (cst c : QS (BX t a l)) = c • cst 1 := by
      funext x; show (c : ℍ[ℝ]) = c • ((1 : ℝ) : ℍ[ℝ]); rw [← Quaternion.coe_smul, smul_eq_mul, mul_one]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, ← e]; abel
  · have h4 := cen_sub_mean ψ
    unfold Cen at h4 ⊢
    have h5 : ∀ x, ((c⁻¹ • (ψ - cst c) : QS (BX t a l)) x).re = c⁻¹ * ((ψ - cst c : QS (BX t a l)) x).re := fun x => by
      rw [Pi.smul_apply, Quaternion.re_smul, smul_eq_mul]
    rw [sum_congr rfl fun x _ => h5 x, ← mul_sum, h4, mul_zero]
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ hc']; linarith

theorem nrm_smul (c : ℝ) (y : ℍ[ℝ]) : nrm (c • y) = (|c|⁻¹ * c) • nrm y := by
  unfold nrm
  rw [norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]; congr 1; ring

theorem sign_sq {c : ℝ} (hc : c ≠ 0) : |c|⁻¹ * c = 1 ∨ |c|⁻¹ * c = -1 := by
  rcases lt_or_gt_of_ne hc with h | h
  · exact Or.inr (by rw [abs_of_neg h]; field_simp)
  · exact Or.inl (by rw [abs_of_pos h, inv_mul_cancel₀ hc])

/-- **The frame near the flat field.** `Γ = ±ψ/|ψ|` is within `4K` of `1`, and its imaginary part solves the wave equation with the source `−div h` up to `177 K²` at every site. -/
theorem low_second (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) (hs : 20000 * m ^ 2 * H ≤ 1) {ψ : QS (BX t a l)} (h : IsLow (bg t a l) u ψ)
    {ω : QS (BX t a l)} (hω0 : ∀ x, (ω x).re = 0) (hω : (bg t a l).Lap ω = -(bg t a l).gf (Bg.quL u)) (hK : H ≤ K) (hK1 : ‖ω‖ ≤ K) (hK2 : ∀ μ, ‖ω - (bg t a l).TL μ ω‖ ≤ K) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ x, ‖σ • nrm (ψ x) - 1‖ ≤ 4 * K) ∧ ‖(bg t a l).Lap (fun x => (σ • nrm (ψ x)).im) + (bg t a l).gf (Bg.quL u)‖ ≤ 177 * K ^ 2 := by
  have h0 : 0 ≤ H := (norm_nonneg _).trans (hH (0, 0, 0, 0) 0)
  have hX : (0 : ℝ) < Fintype.card (BX t a l) := by exact_mod_cast Fintype.card_pos
  have hK0 : 0 ≤ K := h0.trans hK
  obtain ⟨c, φ, hc, hψ, hcen, hφ⟩ := low_split ht ha hl h0 hH (small_of (le_trans (NeZero.pos l) hl) h0 hs) h
  have e1 := low_eq h
  have hl0 : 0 ≤ waveE (bg t a l) u ψ / Fintype.card (BX t a l) := div_nonneg (waveE_nonneg _ _ _) hX.le
  have hl1 := low_le h hH
  set lam := waveE (bg t a l) u ψ / Fintype.card (BX t a l)
  have e2 : LapU (bg t a l) u (cst 1 + φ) = lam • (cst 1 + φ) := by
    rw [hψ, map_smul, smul_comm lam] at e1
    exact smul_right_injective _ hc e1
  obtain ⟨w1, _, w3⟩ := wave_second ht ha hl h0 hH hs hl0 hl1 hcen hφ e2 hω0 hω hK hK1 hK2
  set σ := |c|⁻¹ * c with hσ
  have hσ1 := sign_sq hc
  have hσ2 : σ * σ = 1 := by rcases hσ1 with h1 | h1 <;> rw [hσ, h1] <;> norm_num
  have hΓ : ∀ x, σ • nrm (ψ x) = nrm (1 + φ x) := fun x => by
    have e : ψ x = c • (1 + φ x) := by
      have := congrFun hψ x
      rw [this]; show c • (((1 : ℝ) : ℍ[ℝ]) + φ x) = _; rw [Quaternion.coe_one]
    rw [e, nrm_smul, smul_smul, ← hσ, hσ2, one_smul]
  set e : QS (BX t a l) := fun x => nrm (1 + φ x) - 1 - (φ x).im with he
  have he1 : ∀ x, ‖e x‖ ≤ 4 * ‖φ‖ ^ 2 := fun x => by
    have h1 := norm_le_pi_norm φ x
    refine (nrm_expand (h1.trans (hφ.trans (by norm_num)))).1.trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2; linarith
  have hφ0 := norm_nonneg φ
  refine ⟨σ, hσ1, fun x => ?_, ?_⟩
  · rw [hΓ]
    have e3 : nrm (1 + φ x) - 1 = (φ x).im + e x := (add_sub_cancel (φ x).im (nrm (1 + φ x) - 1)).symm
    rw [e3]
    refine (norm_add_le _ _).trans ((add_le_add ((im_le _).1.trans (norm_le_pi_norm φ x)) (he1 x)).trans ?_)
    nlinarith
  · have e4 : (fun x => (σ • nrm (ψ x)).im) = (fun x => (φ x).im) + fun x => (e x).im := by
      funext x
      rw [hΓ, Pi.add_apply]
      have e5 : nrm (1 + φ x) = 1 + ((φ x).im + e x) := by
        rw [show (φ x).im + e x = nrm (1 + φ x) - 1 from add_sub_cancel (φ x).im (nrm (1 + φ x) - 1), add_sub_cancel]
      rw [e5, Quaternion.im_add, Quaternion.im_one, zero_add, Quaternion.im_add, Quaternion.im_idem]
    have e6 : (bg t a l).Lap (fun x => (φ x).im) + (bg t a l).gf (Bg.quL u) = fun x => (((bg t a l).Lap φ + (bg t a l).gf (Bg.quL u)) x).im := by
      rw [Lap_im]; funext x
      rw [Pi.add_apply, Pi.add_apply, Quaternion.im_add]
      congr 1
      have := Quaternion.re_add_im ((bg t a l).gf (Bg.quL u) x)
      rw [Bg.gf_re, Quaternion.coe_zero, zero_add] at this; exact this.symm
    have e7 : (bg t a l).Lap (fun x => (σ • nrm (ψ x)).im) + (bg t a l).gf (Bg.quL u) = ((bg t a l).Lap (fun x => (φ x).im) + (bg t a l).gf (Bg.quL u)) + (bg t a l).Lap (fun x => (e x).im) := by
      rw [e4, map_add]; abel
    rw [e7, e6]
    have b1 : ‖(fun x => (((bg t a l).Lap φ + (bg t a l).gf (Bg.quL u)) x).im : QS (BX t a l))‖ ≤ 33 * H * K :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (im_le _).1.trans ((norm_le_pi_norm _ x).trans w3)
    have b2 : ‖(fun x => (e x).im : QS (BX t a l))‖ ≤ 4 * ‖φ‖ ^ 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (im_le _).1.trans (he1 x)
    have b3 := Lap_le (bg t a l) (fun x => (e x).im)
    have b4 := pow_le_pow_left₀ hφ0 w1 2
    have b5 := mul_le_mul_of_nonneg_right hK hK0
    refine (norm_add_le _ _).trans ?_
    nlinarith

end frame

end RH.BetterGauge

end

#print axioms RH.BetterGauge.near_const
#print axioms RH.BetterGauge.low_unique
#print axioms RH.BetterGauge.exists_omega
#print axioms RH.BetterGauge.omega_le
#print axioms RH.BetterGauge.wave_second
#print axioms RH.BetterGauge.low_split
#print axioms RH.BetterGauge.low_second
