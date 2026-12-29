import Vendor.Whole.Dec29.TwistedTorus.NearFlat
import Vendor.Whole.Dec29.TwistedTorus.Rate

/-!
# The action in the tree gauge, near the flat field, with its remainder

`fh w` is the action of the field with `1` on the tree and the directions of the quaternions `w` off it, plus the gauge function of the four holonomies, plus the squares of the lengths. Near `w = 1` it is `½ ∑ |FF w|²`.

* **`FF_expand`**: `|FF w − LL (w − 1)| ≤ 34 |w − 1|²` for `|w − 1| ≤ 1/2`, with `|LL| ≤ 8`: neither number depends on the box.
* `fh_low`: `fh w ≥ c |w − 1|²` with `c` of the order of `m⁻⁴`, from `coercive`.
* **`fh_rate`**: Laplace's method with a rate for `fh`. `fh_integral`: its integral is that of the twisted box with the holonomies fixed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 MeasureTheory Filter Topology RH.TransferOperator RH.OneBox RH.ToricCode
open scoped Quaternion

/-! ## A direction to second order -/

theorem im_le (v : ℍ[ℝ]) : ‖v.im‖ ≤ ‖v‖ ∧ |v.re| ≤ ‖v‖ := by
  have h := norm_sq_im v
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.re]) (norm_nonneg _) |>.2, abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖v.im‖]) (norm_nonneg _)⟩

theorem nrm_expand {h : ℍ[ℝ]} (hh : ‖h‖ ≤ 1 / 2) : ‖nrm (1 + h) - 1 - h.im‖ ≤ 4 * ‖h‖ ^ 2 ∧ |‖1 + h‖ - 1 - h.re| ≤ ‖h‖ ^ 2 := by
  obtain ⟨i1, i2⟩ := im_le h
  obtain ⟨i3, i4⟩ := abs_le.1 i2
  set n := ‖1 + h‖ with hn
  have e1 : n ^ 2 = (1 + h.re) ^ 2 + ‖h.im‖ ^ 2 := by
    have := norm_sq_im (1 + h)
    rwa [Quaternion.re_add, Quaternion.re_one, Quaternion.im_add, Quaternion.im_one, zero_add] at this
  have e2 : |n - 1| ≤ ‖h‖ := by
    have := abs_norm_sub_norm_le (1 + h) 1
    rwa [norm_one, add_sub_cancel_left] at this
  obtain ⟨e3, e4⟩ := abs_le.1 e2
  have him := norm_nonneg h.im
  have hh0 := norm_nonneg h
  have e5 : 0 ≤ n - (1 + h.re) := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have e6 : n - (1 + h.re) ≤ ‖h‖ ^ 2 := by
    have a1 : (n - (1 + h.re)) * (n + (1 + h.re)) = ‖h.im‖ ^ 2 := by nlinarith
    have a2 : ‖h.im‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ him i1 2
    nlinarith
  refine ⟨?_, abs_le.2 ⟨by linarith [sq_nonneg ‖h‖], by linarith⟩⟩
  have hn0 : (0 : ℝ) < n := by linarith
  have e7 : nrm (1 + h) - 1 - h.im = n⁻¹ • ((((1 + h.re) - n : ℝ) : ℍ[ℝ]) + (1 - n) • h.im) := by
    have a1 : (1 : ℍ[ℝ]) + h = ((1 + h.re : ℝ) : ℍ[ℝ]) + h.im := by
      have := Quaternion.re_add_im h
      rw [Quaternion.coe_add, Quaternion.coe_one, add_assoc, this]
    have a2 : (1 : ℍ[ℝ]) + h.im = n⁻¹ • (n • (1 + h.im)) := by rw [smul_smul, inv_mul_cancel₀ hn0.ne', one_smul]
    rw [sub_sub, a2, nrm, ← hn, ← smul_sub]
    congr 1
    rw [a1, smul_add, sub_smul, one_smul, Quaternion.coe_sub, show n • (1 : ℍ[ℝ]) = ((n : ℝ) : ℍ[ℝ]) by rw [← Quaternion.coe_one, ← Quaternion.coe_smul, smul_eq_mul, mul_one]]
    abel
  rw [e7, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn0, inv_mul_le_iff₀ hn0]
  have b1 : ‖(((1 + h.re) - n : ℝ) : ℍ[ℝ])‖ ≤ ‖h‖ ^ 2 := by
    rw [Quaternion.norm_coe, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have b2 : ‖(1 - n) • h.im‖ ≤ ‖h‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, sq]; exact mul_le_mul e2 i1 him hh0
  calc _ ≤ ‖h‖ ^ 2 + ‖h‖ ^ 2 := (norm_add_le _ _).trans (add_le_add b1 b2)
    _ ≤ n * (4 * ‖h‖ ^ 2) := by nlinarith [sq_nonneg ‖h‖]

/-! ## The field off the tree -/

variable {t a l : ℕ}

/-- `0` on the tree. -/
def ex0 (t a l : ℕ) : QS (Fr t a l) →ₗ[ℝ] QL (BX t a l) where
  toFun h x μ := if hx : tr x μ then 0 else h ⟨(x, μ), hx⟩
  map_add' h h' := by funext x μ; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c h := by funext x μ; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- `1` on the tree. -/
def exq (w : QS (Fr t a l)) : QL (BX t a l) := fun x μ => if hx : tr x μ then 1 else w ⟨(x, μ), hx⟩

theorem exq_eq (w : QS (Fr t a l)) : exq w = 1 + ex0 t a l (w - 1) := by
  funext x μ
  show exq w x μ = 1 + (if hx : tr x μ then 0 else (w - 1) ⟨(x, μ), hx⟩)
  unfold exq
  split_ifs
  · rw [add_zero]
  · simp

theorem ex0_le (h : QS (Fr t a l)) (x : BX t a l) (μ : Fin 4) : ‖ex0 t a l h x μ‖ ≤ ‖h‖ := by
  show ‖(if hx : tr x μ then 0 else h ⟨(x, μ), hx⟩ : ℍ[ℝ])‖ ≤ _
  split_ifs
  · rw [norm_zero]; exact norm_nonneg _
  · exact norm_le_pi_norm h _

theorem quL_ext (w : QS (Fr t a l)) (hw : ∀ e, w e ≠ 0) : Bg.quL (ext (Bg.rtS w)) = Bg.nL (exq w) := by
  funext x μ
  show qu (if hx : tr x μ then 1 else rt (w ⟨(x, μ), hx⟩)) = nrm (if hx : tr x μ then 1 else w ⟨(x, μ), hx⟩)
  split_ifs with hx
  · rw [qu_one, nrm_one]
  · exact qu_rt' (hw _)

/-- What is left of the directions after the first order. -/
def Rm (w : QS (Fr t a l)) : QL (BX t a l) := fun x μ => Bg.nL (exq w) x μ - 1 - (ex0 t a l (w - 1) x μ).im

theorem Rm_le {w : QS (Fr t a l)} (hw : ‖w - 1‖ ≤ 1 / 2) (x : BX t a l) (μ : Fin 4) : ‖Rm w x μ‖ ≤ 4 * ‖w - 1‖ ^ 2 := by
  have h0 := ex0_le (w - 1) x μ
  have h1 := (nrm_expand (h0.trans hw)).1
  have e : Bg.nL (exq w) x μ = nrm (1 + ex0 t a l (w - 1) x μ) := by unfold Bg.nL; rw [exq_eq]; rfl
  unfold Rm
  rw [e]
  exact h1.trans (by have := pow_le_pow_left₀ (norm_nonneg _) h0 2; linarith)

variable [NeZero t] [NeZero a] [NeZero l]

/-- The four holonomies of a field of quaternions. -/
def hq (t a l : ℕ) [NeZero t] [NeZero a] [NeZero l] : QL (BX t a l) →ₗ[ℝ] QL X₁ where
  toFun w _ μ := w (bs μ) μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The squares: faces, the gauge of the holonomies, lengths. -/
abbrev Kd (t a l : ℕ) : Type := (BX t a l × Fin 4 × Fin 4) ⊕ (X₁ ⊕ Fr t a l)

/-- The functions whose squares are `fh`. -/
def FF (w : QS (Fr t a l)) : Kd t a l → ℍ[ℝ] :=
  Sum.elim (fun p => if p.2.1 < p.2.2 then (bg t a l).opn (Bg.nL (exq w)) p.1 p.2.1 p.2.2 else 0) (Sum.elim (fun x => B₁.gf (hq t a l (Bg.nL (exq w))) x) fun e => ((‖w e‖ - 1 : ℝ) : ℍ[ℝ]))

/-- One face to first order. -/
def lface (D : QL (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : ℍ[ℝ] := ((bg t a l).TL μ (Bg.aL ν D) x - Bg.aL ν D x) - ((bg t a l).TL ν (Bg.aL μ D) x - Bg.aL μ D x)

/-- Their derivative at `1`. -/
def LL (t a l : ℕ) [NeZero t] [NeZero a] [NeZero l] : QS (Fr t a l) →L[ℝ] (Kd t a l → ℍ[ℝ]) := LinearMap.toContinuousLinearMap
  { toFun := fun h => Sum.elim (fun p => if p.2.1 < p.2.2 then lface (ex0 t a l h) p.1 p.2.1 p.2.2 else 0) (Sum.elim (fun x => B₁.gf (hq t a l (ex0 t a l h)) x) fun e => (((h e).re : ℝ) : ℍ[ℝ]))
    map_add' := fun h h' => by
      funext k
      rcases k with p | x | p
      · simp only [Sum.elim_inl, lface, map_add, Pi.add_apply]
        split_ifs <;> abel
      · simp only [Sum.elim_inr, Sum.elim_inl, map_add, Pi.add_apply]
      · simp only [Sum.elim_inr, Pi.add_apply, Quaternion.re_add, Quaternion.coe_add]
    map_smul' := fun c h => by
      funext k
      rcases k with p | x | p
      · simp only [Sum.elim_inl, lface, map_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · rw [smul_sub, smul_sub, smul_sub]
        · rw [smul_zero]
      · simp only [Sum.elim_inr, Sum.elim_inl, map_smul, Pi.smul_apply, RingHom.id_apply]
      · simp only [Sum.elim_inr, Pi.smul_apply, Quaternion.re_smul, RingHom.id_apply, smul_eq_mul, Quaternion.coe_mul, Quaternion.coe_mul_eq_smul] }

theorem LL_face (h : QS (Fr t a l)) (p : BX t a l × Fin 4 × Fin 4) : LL t a l h (Sum.inl p) = if p.2.1 < p.2.2 then lface (ex0 t a l h) p.1 p.2.1 p.2.2 else 0 := rfl
theorem LL_hub (h : QS (Fr t a l)) (x : X₁) : LL t a l h (Sum.inr (Sum.inl x)) = B₁.gf (hq t a l (ex0 t a l h)) x := rfl
theorem LL_len (h : QS (Fr t a l)) (e : Fr t a l) : LL t a l h (Sum.inr (Sum.inr e)) = (((h e).re : ℝ) : ℍ[ℝ]) := rfl

theorem TL_norm {X : Type} [Fintype X] (B : Bg X) (μ : Fin 4) (f : QS X) (x : X) : ‖B.TL μ f x‖ = ‖f (B.τ μ x)‖ := by
  rw [Bg.TL_apply, norm_mul, norm_mul, norm_star, norm_qu, one_mul, mul_one]

theorem TL'_norm {X : Type} [Fintype X] (B : Bg X) (μ : Fin 4) (f : QS X) (x : X) : ‖B.TL' μ f x‖ = ‖f ((B.τ μ).symm x)‖ := by
  show ‖star (qu (B.b μ ((B.τ μ).symm x))) * f ((B.τ μ).symm x) * qu (B.b μ ((B.τ μ).symm x))‖ = _
  rw [norm_mul, norm_mul, norm_star, norm_qu, one_mul, mul_one]

theorem gf_le {X : Type} [Fintype X] (B : Bg X) {w : QL X} {K : ℝ} (h : ∀ x μ, ‖w x μ‖ ≤ K) (x : X) : ‖B.gf w x‖ ≤ 8 * K := by
  have e : B.gf w x = ∑ μ, (B.TL' μ (Bg.aL μ w) x - Bg.aL μ w x) := by rw [Bg.gf_apply, Finset.sum_apply]; rfl
  have h1 : ∀ μ y, ‖Bg.aL μ w y‖ ≤ K := fun μ y => (im_le _).1.trans (h y μ)
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * K) fun μ _ => ?_).trans (le_of_eq ?_))
  · refine (norm_sub_le _ _).trans ?_
    rw [TL'_norm]
    linarith [h1 μ ((B.τ μ).symm x), h1 μ x]
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **The derivative is at most `8`.** -/
theorem LL_le : ‖LL t a l‖ ≤ 8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have hh := norm_nonneg h
  have h1 : ∀ μ y, ‖Bg.aL μ (ex0 t a l h) y‖ ≤ ‖h‖ := fun μ y => (im_le _).1.trans (ex0_le h y μ)
  rcases k with p | x | e
  · rw [LL_face]
    split_ifs
    · unfold lface
      have a1 := norm_sub_le ((bg t a l).TL p.2.1 (Bg.aL p.2.2 (ex0 t a l h)) p.1 - Bg.aL p.2.2 (ex0 t a l h) p.1) ((bg t a l).TL p.2.2 (Bg.aL p.2.1 (ex0 t a l h)) p.1 - Bg.aL p.2.1 (ex0 t a l h) p.1)
      have a2 := norm_sub_le ((bg t a l).TL p.2.1 (Bg.aL p.2.2 (ex0 t a l h)) p.1) (Bg.aL p.2.2 (ex0 t a l h) p.1)
      have a3 := norm_sub_le ((bg t a l).TL p.2.2 (Bg.aL p.2.1 (ex0 t a l h)) p.1) (Bg.aL p.2.1 (ex0 t a l h) p.1)
      rw [TL_norm] at a2 a3
      have b1 := h1 p.2.2 ((bg t a l).τ p.2.1 p.1)
      have b2 := h1 p.2.2 p.1
      have b3 := h1 p.2.1 ((bg t a l).τ p.2.2 p.1)
      have b4 := h1 p.2.1 p.1
      linarith
    · rw [norm_zero]; positivity
  · rw [LL_hub]
    exact gf_le B₁ (fun y μ => ex0_le h (bs μ) μ) x
  · rw [LL_len, Quaternion.norm_coe, Real.norm_eq_abs]
    exact ((im_le _).2.trans (norm_le_pi_norm h e)).trans (by linarith)

theorem TL_one_add (P : QL (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : (bg t a l).Tq μ (fun y => (1 + P) y ν) x = 1 + (bg t a l).TL μ (fun y => P y ν) x := by
  have e : (fun y => (1 + P) y ν) = (fun _ => (1 : ℍ[ℝ])) + fun y => P y ν := rfl
  have h1 : (bg t a l).TL μ (fun _ => (1 : ℍ[ℝ])) x = 1 := Tq_one x μ
  have h2 := congrFun (map_add ((bg t a l).TL μ) (fun _ => (1 : ℍ[ℝ])) fun y => P y ν) x
  rw [Pi.add_apply, h1] at h2
  rw [e]; exact h2

theorem four_terms (p q A B : ℍ[ℝ]) : (1 + p) * (1 + A) - (1 + q) * (1 + B) = (p + A - q - B) + (p * A - q * B) := by noncomm_ring

/-- A face of `1 + P`, exactly. -/
theorem opn_one_add (P : QL (BX t a l)) (x : BX t a l) (μ ν : Fin 4) :
    (bg t a l).opn (1 + P) x μ ν = (P x μ + (bg t a l).TL μ (fun y => P y ν) x - P x ν - (bg t a l).TL ν (fun y => P y μ) x) +
      (P x μ * (bg t a l).TL μ (fun y => P y ν) x - P x ν * (bg t a l).TL ν (fun y => P y μ) x) := by
  unfold Bg.opn
  rw [TL_one_add, TL_one_add]
  exact four_terms (P x μ) (P x ν) _ _

/-- The first order of a face, when the field is `Im D + R`. -/
theorem face_first (D R : QL (BX t a l)) (x : BX t a l) (μ ν : Fin 4) :
    ((D x μ).im + R x μ) + (bg t a l).TL μ (fun y => (D y ν).im + R y ν) x - ((D x ν).im + R x ν) - (bg t a l).TL ν (fun y => (D y μ).im + R y μ) x =
      lface D x μ ν + ((R x μ + (bg t a l).TL μ (fun y => R y ν) x) - (R x ν + (bg t a l).TL ν (fun y => R y μ) x)) := by
  have t1 : ∀ μ ν : Fin 4, (bg t a l).TL μ (fun y => (D y ν).im + R y ν) x = (bg t a l).TL μ (Bg.aL ν D) x + (bg t a l).TL μ (fun y => R y ν) x := fun μ ν => by
    rw [← Pi.add_apply, ← map_add]; rfl
  have t2 : ∀ μ : Fin 4, Bg.aL μ D x = (D x μ).im := fun _ => rfl
  rw [t1, t1]
  unfold lface
  rw [t2, t2]
  abel

/-- **The first order, with its remainder.** -/
theorem FF_expand {w : QS (Fr t a l)} (hw : ‖w - 1‖ ≤ 1 / 2) : ‖FF w - LL t a l (w - 1)‖ ≤ 34 * ‖w - 1‖ ^ 2 := by
  set ρ := ‖w - 1‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  set D := ex0 t a l (w - 1) with hD
  have hR := Rm_le hw
  have hRD : ∀ x μ, Bg.nL (exq w) x μ = 1 + ((D x μ).im + Rm w x μ) := fun x μ => by unfold Rm; abel
  set P : QL (BX t a l) := fun x μ => (D x μ).im + Rm w x μ with hP
  have hn : Bg.nL (exq w) = 1 + P := by funext x μ; exact hRD x μ
  have hP3 : ∀ x μ, ‖P x μ‖ ≤ 3 * ρ := fun x μ => by
    have := (norm_add_le _ _).trans (add_le_add ((im_le (D x μ)).1.trans (ex0_le _ x μ)) (hR x μ))
    nlinarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Pi.sub_apply]
  rcases k with ⟨x, μ, ν⟩ | x | e
  · rw [LL_face]
    show ‖(if μ < ν then (bg t a l).opn (Bg.nL (exq w)) x μ ν else 0) - (if μ < ν then lface D x μ ν else 0)‖ ≤ _
    split_ifs
    · have hf := face_first D (Rm w) x μ ν
      have e : (bg t a l).opn (Bg.nL (exq w)) x μ ν - lface D x μ ν =
          ((Rm w x μ + (bg t a l).TL μ (fun y => Rm w y ν) x) - (Rm w x ν + (bg t a l).TL ν (fun y => Rm w y μ) x)) + (P x μ * (bg t a l).TL μ (fun y => P y ν) x - P x ν * (bg t a l).TL ν (fun y => P y μ) x) := by
        rw [hn, opn_one_add, sub_eq_iff_eq_add]
        have hf' : P x μ + (bg t a l).TL μ (fun y => P y ν) x - P x ν - (bg t a l).TL ν (fun y => P y μ) x = _ := hf
        rw [hf']
        abel
      rw [e]
      have q1 : ‖P x μ * (bg t a l).TL μ (fun y => P y ν) x‖ ≤ 3 * ρ * (3 * ρ) := by rw [norm_mul, TL_norm]; exact mul_le_mul (hP3 _ _) (hP3 _ _) (norm_nonneg _) (by positivity)
      have q2 : ‖P x ν * (bg t a l).TL ν (fun y => P y μ) x‖ ≤ 3 * ρ * (3 * ρ) := by rw [norm_mul, TL_norm]; exact mul_le_mul (hP3 _ _) (hP3 _ _) (norm_nonneg _) (by positivity)
      have r1 : ‖Rm w x μ + (bg t a l).TL μ (fun y => Rm w y ν) x‖ ≤ 8 * ρ ^ 2 := (norm_add_le _ _).trans (by rw [TL_norm]; linarith [hR x μ, hR ((bg t a l).τ μ x) ν])
      have r2 : ‖Rm w x ν + (bg t a l).TL ν (fun y => Rm w y μ) x‖ ≤ 8 * ρ ^ 2 := (norm_add_le _ _).trans (by rw [TL_norm]; linarith [hR x ν, hR ((bg t a l).τ ν x) μ])
      refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add r1 r2)) ((norm_sub_le _ _).trans (add_le_add q1 q2))).trans (le_of_eq (by ring)))
    · rw [sub_zero, norm_zero]; positivity
  · rw [LL_hub]
    show ‖B₁.gf (hq t a l (Bg.nL (exq w))) x - B₁.gf (hq t a l D) x‖ ≤ _
    have e : B₁.gf (hq t a l (Bg.nL (exq w))) - B₁.gf (hq t a l D) = B₁.gf (hq t a l (Rm w)) := by
      have a1 : ∀ v v' : QL X₁, (∀ y μ, (v y μ).im = (v' y μ).im) → B₁.gf v = B₁.gf v' := fun v v' h => by
        rw [Bg.gf_apply, Bg.gf_apply]
        have : ∀ μ, Bg.aL μ v = Bg.aL μ v' := fun μ => by funext y; exact h y μ
        simp only [this]
      rw [← map_sub]
      refine a1 _ _ fun y μ => ?_
      show (Bg.nL (exq w) (bs μ) μ - D (bs μ) μ).im = (Bg.nL (exq w) (bs μ) μ - 1 - (D (bs μ) μ).im).im
      ext <;> simp
    rw [← Pi.sub_apply, e]
    refine (gf_le B₁ (fun y μ => hR (bs μ) μ) x).trans ?_
    nlinarith [sq_nonneg ρ]
  · rw [LL_len]
    show ‖((‖w e‖ - 1 : ℝ) : ℍ[ℝ]) - (((w - 1) e).re : ℍ[ℝ])‖ ≤ _
    have h1 : ‖(w - 1) e‖ ≤ ρ := norm_le_pi_norm (w - 1) e
    have h2 := (nrm_expand (h1.trans hw)).2
    have e1 : (1 : ℍ[ℝ]) + (w - 1) e = w e := by show 1 + (w e - 1) = w e; abel
    rw [e1] at h2
    rw [← Quaternion.coe_sub, Quaternion.norm_coe, Real.norm_eq_abs]
    refine h2.trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg ρ]

/-! ## The function itself -/

/-- **The action in the tree gauge, the gauge function of the holonomies and the squares of the lengths.** -/
def fh (w : QS (Fr t a l)) : ℝ := (bg t a l).act (ext (Bg.rtS w)) + G₁ (hub (ext (Bg.rtS w))) + ∑ e, 1 / 2 * (‖w e‖ - 1) ^ 2

theorem ext_tree (v : Fr t a l → SUN 2) (x : BX t a l) (μ : Fin 4) (h : tr x μ) : ext v x μ = 1 := dif_pos h

theorem continuous_hub : Continuous (hub : Lk (BX t a l) → Lk X₁) := by unfold hub; fun_prop

theorem measurable_fh : Measurable (fh : QS (Fr t a l) → ℝ) := by
  have h1 : Measurable fun w : QS (Fr t a l) => (bg t a l).act (ext (Bg.rtS w)) + G₁ (hub (ext (Bg.rtS w))) :=
    ((((bg t a l).continuous_act.comp continuous_ext).add (continuous_G₁.comp (continuous_hub.comp continuous_ext))).measurable).comp Bg.measurable_rtS
  exact h1.add (by fun_prop : Continuous fun w : QS (Fr t a l) => ∑ e, 1 / 2 * (‖w e‖ - 1) ^ 2).measurable

/-- **It sees the distance from `1`.** -/
theorem fh_low {C : ℝ} (hC : 0 < C) {m : ℕ} (h : ∀ u : Lk (BX t a l), (∀ x μ, tr x μ → u x μ = 1) → dist (Bg.quL u) 1 ^ 2 ≤ C * m ^ 4 * ((bg t a l).act u + G₁ (hub u))) (w : QS (Fr t a l)) :
    1 / (4 + 2 * C * m ^ 4) * ‖w - 1‖ ^ 2 ≤ fh w := by
  set u := ext (Bg.rtS w) with hu
  have h1 := h u (ext_tree _)
  set S := (bg t a l).act u + G₁ (hub u) with hS
  have hS0 : 0 ≤ S := add_nonneg ((bg t a l).act_nonneg u) (G₁_nonneg _)
  set R := ∑ e, 1 / 2 * (‖w e‖ - 1) ^ 2 with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => by positivity
  have hf : fh w = S + R := rfl
  set d := dist (Bg.quL u) 1
  have hd0 : 0 ≤ d := dist_nonneg
  have h2 : ‖w - 1‖ ≤ √(2 * R) + d := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => by
    have a1 : |‖w e‖ - 1| ≤ √(2 * R) := by
      refine abs_le_sqrt ?_
      have := Finset.single_le_sum (f := fun e => 1 / 2 * (‖w e‖ - 1) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ e)
      have : 1 / 2 * (‖w e‖ - 1) ^ 2 ≤ R := this
      linarith
    show ‖w e - 1‖ ≤ _
    by_cases h0 : w e = 0
    · rw [h0, norm_zero, zero_sub, abs_neg, abs_one] at a1
      rw [h0, zero_sub, norm_neg, norm_one]; linarith
    · have b1 : ‖w e - nrm (w e)‖ ≤ √(2 * R) := by rw [dist_nrm h0]; exact a1
      have b2 : ‖nrm (w e) - 1‖ ≤ d := by
        have c1 := (dist_le_pi_dist (Bg.quL u e.1.1) ((1 : QL (BX t a l)) e.1.1) e.1.2).trans (dist_le_pi_dist (Bg.quL u) (1 : QL (BX t a l)) e.1.1)
        rw [dist_eq_norm] at c1
        have c2 : Bg.quL u e.1.1 e.1.2 = nrm (w e) := by
          show qu (if hx : tr e.1.1 e.1.2 then 1 else rt (w ⟨(e.1.1, e.1.2), hx⟩)) = _
          rw [dif_neg e.2]; exact qu_rt' h0
        rw [c2] at c1
        exact c1
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add b1 b2)
  have h3 : ‖w - 1‖ ^ 2 ≤ 2 * (2 * R) + 2 * d ^ 2 := by
    have a1 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have a2 : √(2 * R) ^ 2 = 2 * R := sq_sqrt (by positivity)
    nlinarith [sq_nonneg (√(2 * R) - d)]
  have hpos : 0 < 4 + 2 * C * (m : ℝ) ^ 4 := by positivity
  rw [hf, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
  have : 0 ≤ C * (m : ℝ) ^ 4 := by positivity
  nlinarith [mul_nonneg this hR0, mul_nonneg this hS0]

theorem hub_dist (w : QS (Fr t a l)) (hw : ‖w - 1‖ ≤ 1 / 2) : dist (hq t a l (Bg.nL (exq w))) 1 ≤ 3 * ‖w - 1‖ := by
  refine (dist_pi_le_iff (by positivity)).2 fun x => (dist_pi_le_iff (by positivity)).2 fun μ => ?_
  rw [dist_eq_norm]
  show ‖Bg.nL (exq w) (bs μ) μ - 1‖ ≤ _
  have e : Bg.nL (exq w) (bs μ) μ - 1 = (ex0 t a l (w - 1) (bs μ) μ).im + Rm w (bs μ) μ := by unfold Rm; abel
  rw [e]
  have := (norm_add_le _ _).trans (add_le_add ((im_le (ex0 t a l (w - 1) (bs μ) μ)).1.trans (ex0_le _ (bs μ) μ)) (Rm_le hw (bs μ) μ))
  nlinarith [norm_nonneg (w - 1)]

/-- **Near `1` it is a sum of squares.** -/
theorem fh_sq {w : QS (Fr t a l)} (hw : ‖w - 1‖ ≤ 1 / 2) (hr : 3 * ‖w - 1‖ ≤ r₁) : fh w = 1 / 2 * ∑ k, ‖FF w k‖ ^ 2 := by
  have h0 : ∀ e, w e ≠ 0 := fun e he => by
    have := (norm_le_pi_norm (w - 1) e).trans hw
    rw [Pi.sub_apply, he, Pi.one_apply, zero_sub, norm_neg, norm_one] at this
    norm_num at this
  have hq1 := quL_ext w h0
  have e1 : ∑ p : BX t a l × Fin 4 × Fin 4, ‖FF w (Sum.inl p)‖ ^ 2 = ∑ x : BX t a l, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ‖(bg t a l).opn (Bg.nL (exq w)) x μ ν‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : μ < ν <;> simp [FF, h]
  have e2 : ∑ x : X₁, ‖FF w (Sum.inr (Sum.inl x))‖ ^ 2 = ∑ x, ‖B₁.gf (hq t a l (Bg.nL (exq w))) x‖ ^ 2 := rfl
  have e3 : ∑ e : Fr t a l, ‖FF w (Sum.inr (Sum.inr e))‖ ^ 2 = ∑ e, (‖w e‖ - 1) ^ 2 := Finset.sum_congr rfl fun e _ => by
    show ‖((‖w e‖ - 1 : ℝ) : ℍ[ℝ])‖ ^ 2 = _
    rw [Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
  have e4 : Bg.quL (hub (ext (Bg.rtS w))) = hq t a l (Bg.nL (exq w)) := by rw [← hq1]; rfl
  have e5 : G₁ (hub (ext (Bg.rtS w))) = 1 / 2 * ∑ x, ‖B₁.gf (hq t a l (Bg.nL (exq w))) x‖ ^ 2 := by
    show 1 / 2 * ∑ x, ‖B₁.gf (Bg.quL (hub (ext (Bg.rtS w)))) x‖ ^ 2 + max 0 (dist (Bg.quL (hub (ext (Bg.rtS w)))) 1 - r₁) = _
    rw [e4, max_eq_left (by linarith [hub_dist w hw]), add_zero]
  unfold fh
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, e1, e2, e3, e5, Bg.act_eq_sq, hq1]
  simp only [← Finset.mul_sum]
  ring

/-! ## Its quadratic form -/

/-- The quadratic form. -/
def qh (h : QS (Fr t a l)) : ℝ := 1 / 2 * ∑ k, ‖LL t a l h k‖ ^ 2

theorem qh_up (h : QS (Fr t a l)) : qh h ≤ 32 * Fintype.card (Kd t a l) * ‖h‖ ^ 2 := by
  have h1 : ∀ k, ‖LL t a l h k‖ ^ 2 ≤ 64 * ‖h‖ ^ 2 := fun k => by
    have := (norm_le_pi_norm (LL t a l h) k).trans (((LL t a l).le_opNorm h).trans (mul_le_mul_of_nonneg_right LL_le (norm_nonneg h)))
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith
  have h2 := Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => h1 k
  rw [Finset.card_univ, nsmul_eq_mul] at h2
  unfold qh
  linarith

/-- **The form is as large as the function.** -/
theorem qh_low {c : ℝ} (hlow : ∀ w : QS (Fr t a l), c * ‖w - 1‖ ^ 2 ≤ fh w) (h : QS (Fr t a l)) : c * ‖h‖ ^ 2 ≤ qh h := by
  set φ : ℝ → ℝ := fun s => 1 / 2 * ∑ k, (‖LL t a l h k‖ + 34 * s * ‖h‖ ^ 2) ^ 2 with hφ
  have hc : Continuous φ := by unfold φ; fun_prop
  have h0 : φ 0 = qh h := by simp [φ, qh]
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, c * ‖h‖ ^ 2 ≤ φ s := by
    have hr := r₁_pos
    have e1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s * ‖h‖ < min (1 / 2) (r₁ / 3) := by
      have h1 : Tendsto (fun s : ℝ => s * ‖h‖) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun s : ℝ => s * ‖h‖ := by fun_prop
        have := this.tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact h1.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
    filter_upwards [e1, self_mem_nhdsWithin] with s h1 h2
    have hs0 : (0 : ℝ) < s := h2
    set w : QS (Fr t a l) := 1 + s • h with hw
    have hw1 : w - 1 = s • h := by rw [hw, add_sub_cancel_left]
    have hn : ‖w - 1‖ = s * ‖h‖ := by rw [hw1, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have a1 : ‖w - 1‖ ≤ 1 / 2 := by rw [hn]; exact h1.le.trans (min_le_left _ _)
    have a2 : 3 * ‖w - 1‖ ≤ r₁ := by rw [hn]; linarith [h1.le.trans (min_le_right _ _)]
    have a3 := hlow w
    rw [fh_sq a1 a2, hn] at a3
    have a4 : ∀ k, ‖FF w k‖ ^ 2 ≤ s ^ 2 * (‖LL t a l h k‖ + 34 * s * ‖h‖ ^ 2) ^ 2 := fun k => by
      have b1 := (norm_le_pi_norm (FF w - LL t a l (w - 1)) k).trans (FF_expand a1)
      rw [Pi.sub_apply, hn, hw1, map_smul, Pi.smul_apply] at b1
      have b2 : ‖FF w k‖ ≤ s * (‖LL t a l h k‖ + 34 * s * ‖h‖ ^ 2) := by
        have c1 := norm_le_norm_add_norm_sub' (FF w k) (s • LL t a l h k)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at c1
        nlinarith
      calc _ ≤ (s * (‖LL t a l h k‖ + 34 * s * ‖h‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b2 2
        _ = _ := by ring
    have a5 : 1 / 2 * ∑ k, ‖FF w k‖ ^ 2 ≤ s ^ 2 * φ s := by
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => a4 k
      rw [← Finset.mul_sum] at this
      simp only [hφ]
      linarith
    have a6 : s ^ 2 * (c * ‖h‖ ^ 2) ≤ s ^ 2 * φ s := by nlinarith
    exact le_of_mul_le_mul_left a6 (by positivity)
  have hl : Tendsto φ (𝓝[>] 0) (𝓝 (qh h)) := by rw [← h0]; exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hl hs

theorem qh_form {c : ℝ} (hc : 0 < c) (hlow : ∀ w : QS (Fr t a l), c * ‖w - 1‖ ^ 2 ≤ fh w) : QForm (qh : QS (Fr t a l) → ℝ) where
  cont := by unfold qh; fun_prop
  hom s h := by unfold qh; simp only [map_smul, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]; ring
  low := ⟨c, hc, qh_low hlow⟩

open scoped Bg in
/-- **Laplace's method with a rate for the box in the tree gauge.** -/
theorem fh_rate {c r ε β : ℝ} (hc : 0 < c) (hlow : ∀ w : QS (Fr t a l), c * ‖w - 1‖ ^ 2 ≤ fh w) (hr : 0 < r) (hr1 : 34 * r ≤ 1) (hr2 : 3 * r ≤ r₁) (hε : ε ≤ 1)
    (h1 : 4 * Fintype.card (Fr t a l) * (306 * r * Fintype.card (Kd t a l) / c) ≤ ε) (h1' : 306 * r * Fintype.card (Kd t a l) / c ≤ 1 / 2) (hβ : 0 < β)
    (h2 : exp (-(β * c * r ^ 2 / 2)) * √(2 * (32 * Fintype.card (Kd t a l)) / c) ^ (4 * Fintype.card (Fr t a l)) ≤ ε) :
    (1 - 3 * ε) * ∫ h : QS (Fr t a l), exp (-qh h) ≤ (√β) ^ (4 * Fintype.card (Fr t a l)) * ∫ w : QS (Fr t a l), exp (-(β * fh w)) ∧
      (√β) ^ (4 * Fintype.card (Fr t a l)) * ∫ w : QS (Fr t a l), exp (-(β * fh w)) ≤ (1 + 3 * ε) * ∫ h : QS (Fr t a l), exp (-qh h) := by
  have hq := qh_form hc hlow
  have hK : (0 : ℝ) < Fintype.card (Kd t a l) := by
    have : Nonempty (Kd t a l) := ⟨Sum.inr (Sum.inl (0, 0, 0, 0))⟩
    exact_mod_cast Fintype.card_pos
  have hfin : Module.finrank ℝ (QS (Fr t a l)) = 4 * Fintype.card (Fr t a l) := Bg.finrank_QS
  have h := laplace_rate (volume : Measure (QS (Fr t a l))) (q := qh) (f := fh) (z := 1) (c := c) (C := 32 * Fintype.card (Kd t a l)) (r := r) (η := 306 * r * Fintype.card (Kd t a l) / c) (ε := ε) (β := β) hq hc
    (by positivity) (qh_low hlow) qh_up measurable_fh hlow hr (by positivity) h1' (fun w hw => ?_) hε (by rw [hfin]; push_cast; exact h1) hβ (by rw [hfin]; exact h2)
  · rwa [hfin] at h
  · have a1 : ‖w - 1‖ ≤ 1 / 2 := by linarith
    rw [fh_sq a1 (by linarith)]
    have a2 : ‖FF w - LL t a l (w - 1)‖ ≤ 34 * r * ‖w - 1‖ := (FF_expand a1).trans (by nlinarith [norm_nonneg (w - 1)])
    refine (local_of_deriv (F := FF) (L := LL t a l) (q := qh) hc (fun _ => rfl) (qh_low hlow) (by positivity) hr1 a2).trans (mul_le_mul_of_nonneg_right ?_ (hq.nonneg _))
    calc 34 * r * (Fintype.card (Kd t a l) * (‖LL t a l‖ + 1) / c) ≤ 34 * r * (Fintype.card (Kd t a l) * (8 + 1) / c) := by have := LL_le (t := t) (a := a) (l := l); gcongr
      _ = _ := by ring

/-- **Its integral is that of the box with the holonomies fixed.** -/
theorem fh_integral {β : ℝ} (hβ : 0 < β) :
    ∫ w : QS (Fr t a l), exp (-(β * fh w)) = gam β ^ Fintype.card (Fr t a l) * ∫ u, exp (-(β * ((bg t a l).act (cut u) + G₁ (hub (cut u))))) ∂lkHaar (BX t a l) := by
  have hc : Continuous fun u : Lk (BX t a l) => exp (-(β * ((bg t a l).act u + G₁ (hub u)))) := by
    have h1 := (bg t a l).continuous_act
    have h2 := continuous_G₁.comp (continuous_hub (t := t) (a := a) (l := l))
    exact continuous_exp.comp (continuous_const.mul (h1.add h2)).neg
  have hs := integral_sites hβ (F := fun v : Fr t a l → SUN 2 => exp (-(β * ((bg t a l).act (ext v) + G₁ (hub (ext v)))))) (hc.comp continuous_ext).measurable
  rw [integral_free hc]
  refine Eq.trans ?_ hs
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show exp _ = (∏ e, wt β (w e)) * exp _
  rw [Bg.prod_wt_sites, ← exp_add]
  congr 1
  unfold fh Bg.rtS; ring

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.FF_expand
#print axioms RH.TwistedTorus.fh_rate
#print axioms RH.TwistedTorus.fh_integral
