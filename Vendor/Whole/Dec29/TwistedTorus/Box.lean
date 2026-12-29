import Vendor.Whole.Dec29.TwistedTorus.Average
import Vendor.Whole.Dec29.TwistedTorus.Lines

/-!
# The box `t × a × l × l` with a unit of twist in the small torus

* `bg t a l`: the flat field with `i` on the wall of the third direction and `j` on the wall of the fourth.
* `bg_rigid`: its gauge symmetries are `±1`. `bg_zeros`: the zeros of its action are the four gauge orbits of the flips `±1` across the walls of the two long directions.
* **`no_flat`**: with a second unit of twist in the plane of the two long directions there is no zero at all.
* **`bg_gapped`**: `Gapped (4/l²)`: an imaginary field carried round the small torus comes back turned by `i` or by `j`, so it cannot be covariantly constant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 RH.OneBox RH.TransferOperator RH.ToricCode
open scoped Quaternion

/-- The sites of the box. -/
abbrev BX (t a l : ℕ) : Type := Fin t × Fin a × Fin l × Fin l

variable {t a l : ℕ}

/-- The four shifts of the box. -/
def shf (t a l : ℕ) : Fin 4 → Equiv.Perm (BX t a l) :=
  ![Equiv.prodCongr (finRotate t) (Equiv.refl _), Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (finRotate a) (Equiv.refl _)),
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (finRotate l) (Equiv.refl _))),
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (finRotate l)))]

/-- The sides. -/
def side (t a l : ℕ) : Fin 4 → ℕ := ![t, a, l, l]

/-- The coordinates as numbers. -/
def crd (x : BX t a l) : Fin 4 → ℕ := ![(x.1 : ℕ), (x.2.1 : ℕ), (x.2.2.1 : ℕ), (x.2.2.2 : ℕ)]

/-- The point is on the wall of the direction `μ`. -/
def wall (μ : Fin 4) (x : BX t a l) : Prop := crd x μ + 1 = side t a l μ

instance (μ : Fin 4) (x : BX t a l) : Decidable (wall μ x) := inferInstanceAs (Decidable (crd x μ + 1 = side t a l μ))

theorem crd_off {μ : Fin 4} {x : BX t a l} (h : ¬ wall μ x) : crd (shf t a l μ x) = Function.update (crd x) μ (crd x μ + 1) := by
  funext ν
  fin_cases μ <;> fin_cases ν <;> first
    | rfl
    | exact rot_val h

theorem crd_on {μ : Fin 4} {x : BX t a l} (h : wall μ x) : crd (shf t a l μ x) = Function.update (crd x) μ 0 := by
  funext ν
  fin_cases μ <;> fin_cases ν <;> first
    | rfl
    | exact rot_last h

theorem crd_ne {μ ν : Fin 4} (h : ν ≠ μ) (x : BX t a l) : crd (shf t a l μ x) ν = crd x ν := by
  by_cases hw : wall μ x
  · rw [crd_on hw, Function.update_of_ne h]
  · rw [crd_off hw, Function.update_of_ne h]

theorem wall_ne {μ ν : Fin 4} (h : ν ≠ μ) (x : BX t a l) : wall ν (shf t a l μ x) ↔ wall ν x := by
  unfold wall; rw [crd_ne h]

theorem shf_comm (μ ν : Fin 4) (x : BX t a l) : shf t a l μ (shf t a l ν x) = shf t a l ν (shf t a l μ x) := by
  fin_cases μ <;> fin_cases ν <;> rfl

/-- The turn on each wall. -/
def turnW : Fin 4 → SUN 2 := ![1, 1, eI, eJ]

/-- The flat twisted field. -/
def bW (μ : Fin 4) (x : BX t a l) : SUN 2 := if wall μ x then turnW μ else 1

/-- The twist of the small torus: `−1` on the faces of the plane `(2, 3)` at the corner of its two walls. -/
def sW (x : BX t a l) (μ ν : Fin 4) : SUN 2 := if ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)) ∧ wall 2 x ∧ wall 3 x then negOne else 1

theorem faceSign_sW : FaceSign (sW (t := t) (a := a) (l := l)) where
  symm x μ ν := by
    unfold sW
    exact if_congr (and_congr_left' ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩) rfl rfl
  central x μ ν g := by unfold sW; split_ifs <;> simp [negOne_central]
  sq x μ ν := by unfold sW; split_ifs <;> simp [negOne_sq]

theorem turn_comm (μ ν : Fin 4) (h : ¬ ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2))) : turnW μ * turnW ν = turnW ν * turnW μ := by
  fin_cases μ <;> fin_cases ν <;> simp [turnW] at h ⊢

theorem eJ_eI : eJ * eI = negOne * (eI * eJ) := by rw [eI_eJ, ← mul_assoc, negOne_sq, one_mul]

theorem flat_bW (x : BX t a l) (μ ν : Fin 4) : bW μ x * bW ν (shf t a l μ x) = sW x μ ν * (bW ν x * bW μ (shf t a l ν x)) := by
  by_cases h : μ = ν
  · subst h
    have : ¬ (((μ = 2 ∧ μ = 3) ∨ (μ = 3 ∧ μ = 2)) ∧ wall 2 x ∧ wall 3 x) := by
      rintro ⟨h | h, -⟩ <;> exact absurd (h.1.symm.trans h.2) (by decide)
    rw [sW, if_neg this, one_mul]
  · have e1 : bW ν (shf t a l μ x) = bW ν x := by unfold bW; exact if_congr (wall_ne (Ne.symm h) x) rfl rfl
    have e2 : bW μ (shf t a l ν x) = bW μ x := by unfold bW; exact if_congr (wall_ne h x) rfl rfl
    rw [e1, e2]
    by_cases hp : (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)
    · unfold bW sW
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases w2 : wall 2 x <;> by_cases w3 : wall 3 x <;> simp [w2, w3]
        exact eI_eJ
      · by_cases w2 : wall 2 x <;> by_cases w3 : wall 3 x <;> simp [w2, w3]
        exact eJ_eI
    · have hs : sW x μ ν = 1 := if_neg fun h => hp h.1
      rw [hs, one_mul]
      unfold bW
      split_ifs
      · exact turn_comm μ ν hp
      · simp
      · simp
      · simp

/-- **The flat twisted field of the box.** -/
def bg (t a l : ℕ) : Bg (BX t a l) where
  τ := shf t a l
  comm := shf_comm
  b := bW
  s := sW
  sign := faceSign_sW
  flat := flat_bW

/-! ## The holonomies -/

variable [NeZero t] [NeZero a] [NeZero l]

/-- The first point. -/
def org : BX t a l := (0, 0, 0, 0)

/-- The point reached by `k μ` steps in each direction. -/
def walk (k : Fin 4 → ℕ) (x : BX t a l) : BX t a l := (shf t a l 3)^[k 3] ((shf t a l 2)^[k 2] ((shf t a l 1)^[k 1] ((shf t a l 0)^[k 0] x)))

theorem iter_shf (n : ℕ) (x : BX t a l) : (shf t a l 0)^[n] x = ((finRotate t)^[n] x.1, x.2) ∧ (shf t a l 1)^[n] x = (x.1, (finRotate a)^[n] x.2.1, x.2.2) ∧
    (shf t a l 2)^[n] x = (x.1, x.2.1, (finRotate l)^[n] x.2.2.1, x.2.2.2) ∧ (shf t a l 3)^[n] x = (x.1, x.2.1, x.2.2.1, (finRotate l)^[n] x.2.2.2) := by
  induction n generalizing x with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ, Function.comp_apply]
    exact ⟨(ih _).1, (ih _).2.1, (ih _).2.2.1, (ih _).2.2.2⟩

theorem walk_crd (x : BX t a l) : walk (crd x) org = x := by
  unfold walk
  rw [(iter_shf _ _).1, (iter_shf _ _).2.1, (iter_shf _ _).2.2.1, (iter_shf _ _).2.2.2]
  exact Prod.ext (rot_iter x.1) (Prod.ext (rot_iter x.2.1) (Prod.ext (rot_iter x.2.2.1) (rot_iter x.2.2.2)))

theorem round_org (μ : Fin 4) : (shf t a l μ)^[side t a l μ] org = org := by
  fin_cases μ
  · exact ((iter_shf t org).1).trans (Prod.ext (rot_round t) rfl)
  · exact ((iter_shf a org).2.1).trans (Prod.ext rfl (Prod.ext (rot_round a) rfl))
  · exact ((iter_shf l org).2.2.1).trans (Prod.ext rfl (Prod.ext rfl (Prod.ext (rot_round l) rfl)))
  · exact ((iter_shf l org).2.2.2).trans (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (rot_round l))))

/-- One covariant step with the field `u`. -/
def Wop (u : Lk (BX t a l)) (μ : Fin 4) (φ : BX t a l → SUN 2) : BX t a l → SUN 2 := fun x => u x μ * (bg t a l).T μ φ x

theorem Wop_eq (u : Lk (BX t a l)) (μ : Fin 4) (φ : BX t a l → SUN 2) (x : BX t a l) : Wop u μ φ x = u x μ * bW μ x * φ (shf t a l μ x) * (bW μ x)⁻¹ := by
  show u x μ * (bW μ x * φ (shf t a l μ x) * (bW μ x)⁻¹) = _
  group

theorem frm_Wop (u : Lk (BX t a l)) (μ : Fin 4) : Frm (Wop u μ) (shf t a l μ) := ⟨fun x => u x μ * bW μ x, fun x => (bW μ x)⁻¹, Wop_eq u μ⟩

/-- **Once round a direction**: a turn on the left and the turn of the wall on the right. -/
theorem round_Wop (u : Lk (BX t a l)) (μ : Fin 4) : ∃ A : SUN 2, ∀ φ, (Wop u μ)^[side t a l μ] φ org = A * φ org * (turnW μ)⁻¹ := by
  obtain ⟨A, hA⟩ := frm_line (P := Wop u μ) (ρ := shf t a l μ) (A := fun x => u x μ * bW μ x) (σ := bW μ) (Wop_eq u μ) (side t a l μ)
  refine ⟨A org, fun φ => ?_⟩
  rw [hA, round_org]
  congr 2
  have h : ∀ x : BX t a l, sg (bW μ) (shf t a l μ) (side t a l μ) x = turnW μ := fun x => by
    fin_cases μ
    · exact sg_wall (n := t) (p := fun x : BX t a l => x.1) (ρ := shf t a l 0) (fun _ => rfl) (σ := bW 0) (w := fun _ => turnW 0) (fun _ => rfl) (fun _ => rfl) x
    · exact sg_wall (n := a) (p := fun x : BX t a l => x.2.1) (ρ := shf t a l 1) (fun _ => rfl) (σ := bW 1) (w := fun _ => turnW 1) (fun _ => rfl) (fun _ => rfl) x
    · exact sg_wall (n := l) (p := fun x : BX t a l => x.2.2.1) (ρ := shf t a l 2) (fun _ => rfl) (σ := bW 2) (w := fun _ => turnW 2) (fun _ => rfl) (fun _ => rfl) x
    · exact sg_wall (n := l) (p := fun x : BX t a l => x.2.2.2) (ρ := shf t a l 3) (fun _ => rfl) (σ := bW 3) (w := fun _ => turnW 3) (fun _ => rfl) (fun _ => rfl) x
  exact h org

omit [NeZero t] [NeZero a] [NeZero l] in
/-- Two steps in two orders differ by the holonomy of the face. -/
theorem Wop_swap (u : Lk (BX t a l)) (μ ν : Fin 4) (φ : BX t a l → SUN 2) (x : BX t a l) :
    Wop u μ (Wop u ν φ) x = (bg t a l).face u x μ ν * Wop u ν (Wop u μ φ) x := by
  have h1 : ∀ μ ν, Wop u μ (Wop u ν φ) x = u x μ * (bg t a l).T μ (fun y => u y ν) x * (bg t a l).T μ ((bg t a l).T ν φ) x := fun μ ν => by
    show u x μ * (bg t a l).T μ (fun y => u y ν * (bg t a l).T ν φ y) x = _
    rw [Bg.T_mul, mul_assoc]
  rw [h1 μ ν, h1 ν μ, (bg t a l).T_comm ν μ φ]
  unfold Bg.face
  group

omit [NeZero t] [NeZero a] [NeZero l] in
theorem plaq_zero {g : SUN 2} (h : plaq 2 g = 0) : g = 1 := by
  rw [plaq_eq_norm] at h
  have h1 : ‖qu g - 1‖ = 0 := by
    have : ‖qu g - 1‖ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  exact qu_injective ((sub_eq_zero.1 (norm_eq_zero.1 h1)).trans qu_one.symm)

omit [NeZero t] [NeZero a] [NeZero l] in
theorem face_swap (u : Lk (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : (bg t a l).face u x ν μ = ((bg t a l).face u x μ ν)⁻¹ := by
  unfold Bg.face; group

/-- The covariant steps along all four directions. -/
def Wk (u : Lk (BX t a l)) (k : Fin 4 → ℕ) (φ : BX t a l → SUN 2) : BX t a l → SUN 2 :=
  (Wop u 0)^[k 0] ((Wop u 1)^[k 1] ((Wop u 2)^[k 2] ((Wop u 3)^[k 3] φ)))

theorem frm_Wk (u : Lk (BX t a l)) (k : Fin 4 → ℕ) : Frm (Wk u k) (walk k) := by
  have h0 := (frm_Wop u 0).iterate (k 0)
  have h1 := (frm_Wop u 1).iterate (k 1)
  have h2 := (frm_Wop u 2).iterate (k 2)
  have h3 := (frm_Wop u 3).iterate (k 3)
  obtain ⟨A0, D0, h0⟩ := h0
  obtain ⟨A1, D1, h1⟩ := h1
  obtain ⟨A2, D2, h2⟩ := h2
  obtain ⟨A3, D3, h3⟩ := h3
  refine ⟨fun x => A0 x * (A1 ((shf t a l 0)^[k 0] x) * (A2 ((shf t a l 1)^[k 1] ((shf t a l 0)^[k 0] x)) * A3 ((shf t a l 2)^[k 2] ((shf t a l 1)^[k 1] ((shf t a l 0)^[k 0] x))))),
    fun x => D3 ((shf t a l 2)^[k 2] ((shf t a l 1)^[k 1] ((shf t a l 0)^[k 0] x))) * D2 ((shf t a l 1)^[k 1] ((shf t a l 0)^[k 0] x)) * D1 ((shf t a l 0)^[k 0] x) * D0 x, fun φ x => ?_⟩
  unfold Wk walk
  rw [h0, h1, h2, h3]
  simp only [mul_assoc]

theorem Wk_step {u : Lk (BX t a l)} (hc : ∀ μ ν, Function.Commute (Wop u μ) (Wop u ν)) (k : Fin 4 → ℕ) (μ : Fin 4) (n : ℕ) (φ : BX t a l → SUN 2) :
    Wk u (Function.update k μ (k μ + n)) φ = (Wop u μ)^[n] (Wk u k φ) := by
  have hci : ∀ (μ ν : Fin 4) (m n : ℕ) (φ : BX t a l → SUN 2), (Wop u μ)^[m] ((Wop u ν)^[n] φ) = (Wop u ν)^[n] ((Wop u μ)^[m] φ) := fun μ ν m n φ => ((hc μ ν).iterate_iterate m n) φ
  have ha : ∀ (μ : Fin 4) (m n : ℕ) (φ : BX t a l → SUN 2), (Wop u μ)^[m + n] φ = (Wop u μ)^[n] ((Wop u μ)^[m] φ) := fun μ m n φ => by rw [add_comm, Function.iterate_add_apply]
  unfold Wk
  fin_cases μ
  · show (Wop u 0)^[k 0 + n] _ = _
    rw [ha]; rfl
  · show (Wop u 0)^[k 0] ((Wop u 1)^[k 1 + n] _) = _
    rw [ha, hci 0 1]; rfl
  · show (Wop u 0)^[k 0] ((Wop u 1)^[k 1] ((Wop u 2)^[k 2 + n] _)) = _
    rw [ha, hci 1 2, hci 0 2]; rfl
  · show (Wop u 0)^[k 0] ((Wop u 1)^[k 1] ((Wop u 2)^[k 2] ((Wop u 3)^[k 3 + n] _))) = _
    rw [ha, hci 2 3, hci 1 3, hci 0 3]; rfl

/-- The signs `±1` across the walls of the two long directions. -/
def cW (e : Bool × Bool) (x : BX t a l) (μ : Fin 4) : SUN 2 := if (μ = 0 ∧ e.1 = true ∧ wall 0 x) ∨ (μ = 1 ∧ e.2 = true ∧ wall 1 x) then negOne else 1

omit [NeZero t] [NeZero a] [NeZero l] in
theorem sgn_cW (e : Bool × Bool) : (bg t a l).Sgn (cW e) where
  central x μ g := by unfold cW; split_ifs <;> simp [negOne_central]
  sq x μ := by unfold cW; split_ifs <;> simp [negOne_sq]
  shift x μ ν h := by
    unfold cW
    refine if_congr ?_ rfl rfl
    have h0 : μ = 0 → (wall 0 (shf t a l ν x) ↔ wall 0 x) := fun h' => wall_ne (h' ▸ h) x
    have h1 : μ = 1 → (wall 1 (shf t a l ν x) ↔ wall 1 x) := fun h' => wall_ne (h' ▸ h) x
    exact or_congr (and_congr_right fun h' => and_congr_right' (h0 h')) (and_congr_right fun h' => and_congr_right' (h1 h'))

/-- Two commuting steps give a relation between their holonomies. -/
theorem hol_pair {u : Lk (BX t a l)} {A : Fin 4 → SUN 2} (hA : ∀ μ φ, (Wop u μ)^[side t a l μ] φ org = A μ * φ org * (turnW μ)⁻¹) {μ ν : Fin 4} (h : Function.Commute (Wop u μ) (Wop u ν)) :
    A μ * A ν * ((turnW ν)⁻¹ * (turnW μ)⁻¹) = A ν * A μ * ((turnW μ)⁻¹ * (turnW ν)⁻¹) := by
  have h := congrFun ((h.iterate_iterate (side t a l μ) (side t a l ν)) (fun _ => 1)) org
  rw [hA, hA, hA, hA] at h
  simp only [mul_one] at h
  calc _ = A μ * (A ν * (turnW ν)⁻¹) * (turnW μ)⁻¹ := by group
    _ = _ := by rw [h]; group

omit [NeZero t] [NeZero a] [NeZero l] in
theorem hol_23 {A : Fin 4 → SUN 2} (h : A 2 * A 3 * ((turnW 3)⁻¹ * (turnW 2)⁻¹) = A 3 * A 2 * ((turnW 2)⁻¹ * (turnW 3)⁻¹)) : A 2 * A 3 = negOne * (A 3 * A 2) := by
  have e1 : (turnW 3)⁻¹ * (turnW 2)⁻¹ = (eI * eJ)⁻¹ := by rw [mul_inv_rev]; rfl
  have e2 : (turnW 2)⁻¹ * (turnW 3)⁻¹ = (eJ * eI)⁻¹ := by rw [mul_inv_rev]; rfl
  rw [e1, e2, mul_inv_eq_iff_eq_mul] at h
  calc A 2 * A 3 = A 3 * A 2 * (eJ * eI)⁻¹ * (negOne * (eJ * eI)) := by rw [h, eI_eJ]
    _ = A 3 * A 2 * (eJ * eI)⁻¹ * ((eJ * eI) * negOne) := by rw [negOne_central]
    _ = A 3 * A 2 * negOne := by group
    _ = _ := by rw [negOne_central]

omit [NeZero t] [NeZero a] [NeZero l] in
/-- What commutes with an anticommuting pair is `±1`. -/
theorem pm_of_comm {A B C c : SUN 2} (hc2 : A * c = c * eI) (hc3 : B * c = c * eJ) (h2 : C * A = A * C) (h3 : C * B = B * C) : C = 1 ∨ C = negOne := by
  have k2 : c⁻¹ * C * c * eI = eI * (c⁻¹ * C * c) := by
    calc c⁻¹ * C * c * eI = c⁻¹ * C * (c * eI) := by group
      _ = c⁻¹ * (C * A) * c := by rw [← hc2]; group
      _ = c⁻¹ * (A * c) * (c⁻¹ * C * c) := by rw [h2]; group
      _ = _ := by rw [hc2]; group
  have k3 : c⁻¹ * C * c * eJ = eJ * (c⁻¹ * C * c) := by
    calc c⁻¹ * C * c * eJ = c⁻¹ * C * (c * eJ) := by group
      _ = c⁻¹ * (C * B) * c := by rw [← hc3]; group
      _ = c⁻¹ * (B * c) * (c⁻¹ * C * c) := by rw [h3]; group
      _ = _ := by rw [hc3]; group
  have e : C = c * (c⁻¹ * C * c) * c⁻¹ := by group
  rcases central_units k2 k3 with h | h
  · left; rw [e, h]; group
  · right; rw [e, h, ← negOne_central]; group

/-- The holonomies of commuting steps: `±1` round the long directions, and a frame in which they are `i` and `j` round the short ones. -/
theorem hol_frame {u : Lk (BX t a l)} (hc : ∀ μ ν, Function.Commute (Wop u μ) (Wop u ν)) :
    ∃ (c : SUN 2) (e : Bool × Bool), ∀ (μ : Fin 4) (φ : BX t a l → SUN 2), φ org = c → (Wop u μ)^[side t a l μ] φ org = (if (μ = 0 ∧ e.1 = true) ∨ (μ = 1 ∧ e.2 = true) then negOne else 1) * c := by
  choose A hA using round_Wop u
  have h01 : ∀ μ : Fin 4, turnW μ = 1 → ∀ ν, A μ * A ν = A ν * A μ := fun μ hμ ν => by
    have h := hol_pair hA (hc μ ν)
    rw [hμ] at h
    simpa using h
  obtain ⟨c, hc2, hc3⟩ := quat_pair (hol_23 (hol_pair hA (hc 2 3)))
  have hpm : ∀ μ : Fin 4, turnW μ = 1 → A μ = 1 ∨ A μ = negOne := fun μ hμ => pm_of_comm hc2 hc3 (h01 μ hμ 2) (h01 μ hμ 3)
  classical
  refine ⟨c, (decide (A 0 = negOne), decide (A 1 = negOne)), fun μ φ hφ => ?_⟩
  have pick : ∀ g : SUN 2, g = 1 ∨ g = negOne → (if g = negOne then negOne else 1) = g := fun g hg => by
    by_cases h' : g = negOne
    · rw [if_pos h', h']
    · rw [if_neg h']; exact (hg.resolve_right h').symm
  rw [hA, hφ]
  fin_cases μ
  · have h := pick _ (hpm 0 rfl)
    simp only [Fin.zero_eta, Fin.isValue, true_and, decide_eq_true_eq, zero_ne_one, false_and, or_false]
    rw [h]; simp [turnW]
  · have h := pick _ (hpm 1 rfl)
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, false_and, true_and, decide_eq_true_eq, false_or]
    rw [h]; simp [turnW]
  · show A 2 * c * eI⁻¹ = _
    rw [hc2]; simp
  · show A 3 * c * eJ⁻¹ = _
    rw [hc3]; simp

/-- **A field with commuting steps is a gauge transform of a flip of the flat one.** -/
theorem orbit_of_commute {u : Lk (BX t a l)} (hc : ∀ μ ν, Function.Commute (Wop u μ) (Wop u ν)) : ∃ (e : Bool × Bool) (g : BX t a l → SUN 2), u = (bg t a l).gact g (Bg.flip (cW e) 1) := by
  obtain ⟨c, e, hol⟩ := hol_frame hc
  choose A D hAD using fun k => frm_Wk u k
  set φ : BX t a l → SUN 2 := fun x => (A (crd x) org)⁻¹ * c * (D (crd x) org)⁻¹ with hφ
  have star : ∀ x, Wk u (crd x) φ org = c := fun x => by rw [hAD, walk_crd, hφ]; group
  have hcc : ∀ (μ : Fin 4) (k : Fin 4 → ℕ) (χ : BX t a l → SUN 2), Wk u k (Wop u μ χ) = Wop u μ (Wk u k χ) := fun μ k χ => by
    have h : ∀ (ν : Fin 4) (n : ℕ) (χ : BX t a l → SUN 2), (Wop u ν)^[n] (Wop u μ χ) = Wop u μ ((Wop u ν)^[n] χ) := fun ν n χ => (((hc μ ν).iterate_right n) χ).symm
    unfold Wk
    rw [h, h, h, h]
  have main : ∀ μ x, Wop u μ φ x = cW e x μ * φ x := fun μ x => by
    have h1 : Wk u (crd x) (Wop u μ φ) org = cW e x μ * c := by
      rw [hcc]
      have h2 : Wop u μ (Wk u (crd x) φ) = Wk u (Function.update (crd x) μ (crd x μ + 1)) φ := (Wk_step hc (crd x) μ 1 φ).symm
      rw [h2]
      by_cases hw : wall μ x
      · have h3 : Function.update (crd x) μ (crd x μ + 1) = Function.update (crd (shf t a l μ x)) μ (crd (shf t a l μ x) μ + side t a l μ) := by
          rw [crd_on hw, Function.update_self, zero_add, Function.update_idem]; congr 1
        rw [h3, Wk_step hc, hol μ _ (star _)]
        congr 1
        unfold cW
        refine if_congr ?_ rfl rfl
        constructor
        · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact Or.inl ⟨rfl, h, hw⟩
          · exact Or.inr ⟨rfl, h, hw⟩
        · rintro (⟨rfl, h, -⟩ | ⟨rfl, h, -⟩)
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inr ⟨rfl, h⟩
      · rw [← crd_off hw, star, cW, if_neg, one_mul]
        rintro (⟨rfl, -, h⟩ | ⟨rfl, -, h⟩) <;> exact hw h
    rw [hAD, walk_crd] at h1
    have h4 : Wop u μ φ x = (A (crd x) org)⁻¹ * (cW e x μ * c) * (D (crd x) org)⁻¹ := by rw [← h1]; group
    rw [h4, ← mul_assoc, ← (sgn_cW e).central x μ, mul_assoc, mul_assoc, hφ]
    simp only [mul_assoc]
  refine ⟨e, φ, ?_⟩
  funext x μ
  show u x μ = φ x * (cW e x μ * 1) * ((bg t a l).T μ φ x)⁻¹
  rw [eq_mul_inv_iff_mul_eq, mul_one, ← (sgn_cW e).central]
  exact main μ x

omit [NeZero t] [NeZero a] [NeZero l] in
theorem commute_of_act {u : Lk (BX t a l)} (h : (bg t a l).act u = 0) (μ ν : Fin 4) : Function.Commute (Wop u μ) (Wop u ν) := by
  have hf : ∀ x (μ ν : Fin 4), μ < ν → (bg t a l).face u x μ ν = 1 := fun x μ ν hμν => by
    unfold Bg.act at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => plaq_nonneg 2 _).1 h x (Finset.mem_univ x)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => plaq_nonneg 2 _).1 h1 μ (Finset.mem_univ μ)
    exact plaq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun ν _ => plaq_nonneg 2 _).1 h2 ν (by simp [hμν]))
  intro φ
  funext x
  rw [Wop_swap]
  rcases lt_trichotomy μ ν with h1 | h1 | h1
  · rw [hf x μ ν h1, one_mul]
  · subst h1; unfold Bg.face; group
  · rw [face_swap, hf x ν μ h1, inv_one, one_mul]

omit [NeZero t] [NeZero a] [NeZero l] in
theorem negOne_ne : (negOne : SUN 2) ≠ 1 := fun h => by
  have h1 := congrArg RH.SharedLink.c0 h
  rw [cN.1, c1'.1] at h1
  norm_num at h1

/-- **The zeros of the action of the twisted box.** -/
theorem bg_zeros : (bg t a l).Zeros (cW (t := t) (a := a) (l := l)) where
  sgn := sgn_cW
  orbit u hu := orbit_of_commute (commute_of_act hu)
  apart e e' he g h := by
    have hT : ∀ μ x, (bg t a l).T μ g x = g x * (cW e x μ * cW e' x μ) := fun μ x => by
      have h1 := congrFun (congrFun h x) μ
      change g x * (cW e x μ * (cW e' x μ * 1)) * ((bg t a l).T μ g x)⁻¹ = 1 at h1
      rw [mul_one, mul_inv_eq_one] at h1
      exact h1.symm
    have hone : ∀ μ : Fin 4, turnW μ = 1 → ∀ x, g (shf t a l μ x) = g x * (cW e x μ * cW e' x μ) := fun μ hμ x => by
      rw [← hT μ x]
      show _ = bW μ x * g (shf t a l μ x) * (bW μ x)⁻¹
      have : bW μ x = 1 := by unfold bW; rw [hμ, ite_self]
      rw [this]; simp
    by_cases h1 : e.1 = e'.1
    · have h2 : e.2 ≠ e'.2 := fun h2 => he (Prod.ext h1 h2)
      -- round the second direction
      let f : Fin a → SUN 2 := fun i => g (0, i, 0, 0)
      have hoff : ∀ i, ¬ lastPt i → f (finRotate a i) = f i := fun i hi => by
        have h3 := hone 1 rfl (0, i, 0, 0)
        have hw : ¬ wall 1 ((0, i, 0, 0) : BX t a l) := hi
        have e1 : ∀ e, cW e ((0, i, 0, 0) : BX t a l) 1 = 1 := fun e => by unfold cW; rw [if_neg]; rintro (⟨h, -⟩ | ⟨-, -, h⟩); exacts [absurd h (by decide), hw h]
        rw [e1, e1, mul_one, mul_one] at h3
        exact h3
      obtain ⟨i, hi⟩ : ∃ i : Fin a, lastPt i := ⟨⟨a - 1, by have := NeZero.pos a; omega⟩, by unfold lastPt; have := NeZero.pos a; simp only; omega⟩
      have h3 := hone 1 rfl (0, i, 0, 0)
      have h4 := line_wall hoff hi
      have hw : wall 1 ((0, i, 0, 0) : BX t a l) := hi
      have e1 : cW e ((0, i, 0, 0) : BX t a l) 1 * cW e' ((0, i, 0, 0) : BX t a l) 1 = negOne := by
        unfold cW
        rcases Bool.eq_false_or_eq_true e.2 with k | k <;> rcases Bool.eq_false_or_eq_true e'.2 with k' | k' <;> simp [k, k', hw] at h2 ⊢
      rw [e1] at h3
      exact negOne_ne (mul_left_cancel (a := f i) (by rw [mul_one]; exact h3.symm.trans h4))
    · -- round the first direction
      let f : Fin t → SUN 2 := fun i => g (i, 0, 0, 0)
      have hoff : ∀ i, ¬ lastPt i → f (finRotate t i) = f i := fun i hi => by
        have h3 := hone 0 rfl (i, 0, 0, 0)
        have hw : ¬ wall 0 ((i, 0, 0, 0) : BX t a l) := hi
        have e1 : ∀ e, cW e ((i, 0, 0, 0) : BX t a l) 0 = 1 := fun e => by unfold cW; rw [if_neg]; rintro (⟨-, -, h⟩ | ⟨h, -⟩); exacts [hw h, absurd h (by decide)]
        rw [e1, e1, mul_one, mul_one] at h3
        exact h3
      obtain ⟨i, hi⟩ : ∃ i : Fin t, lastPt i := ⟨⟨t - 1, by have := NeZero.pos t; omega⟩, by unfold lastPt; have := NeZero.pos t; simp only; omega⟩
      have h3 := hone 0 rfl (i, 0, 0, 0)
      have h4 := line_wall hoff hi
      have hw : wall 0 ((i, 0, 0, 0) : BX t a l) := hi
      have e1 : cW e ((i, 0, 0, 0) : BX t a l) 0 * cW e' ((i, 0, 0, 0) : BX t a l) 0 = negOne := by
        unfold cW
        rcases Bool.eq_false_or_eq_true e.1 with k | k <;> rcases Bool.eq_false_or_eq_true e'.1 with k' | k' <;> simp [k, k', hw] at h1 ⊢
      rw [e1] at h3
      exact negOne_ne (mul_left_cancel (a := f i) (by rw [mul_one]; exact h3.symm.trans h4))

/-! ## A second unit of twist -/

/-- `−1` on the faces of the plane `(0, 1)` at the corner of its two walls. -/
def s01 (x : BX t a l) (μ ν : Fin 4) : SUN 2 := if ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ wall 0 x ∧ wall 1 x then negOne else 1

/-- **With both units of twist no field is flat.** -/
theorem no_flat (u : Lk (BX t a l)) (h : ∀ x (μ ν : Fin 4), μ < ν → s01 x μ ν * (bg t a l).face u x μ ν = 1) : False := by
  have hf : ∀ x (μ ν : Fin 4), μ < ν → (bg t a l).face u x μ ν = s01 x μ ν := fun x μ ν hμν => by
    have h1 := h x μ ν hμν
    have h2 : s01 x μ ν * s01 x μ ν = 1 := by unfold s01; split_ifs <;> simp [negOne_sq]
    exact mul_left_cancel (h1.trans h2.symm)
  have hcom : ∀ μ ν : Fin 4, μ < ν → ¬ (μ = 0 ∧ ν = 1) → Function.Commute (Wop u μ) (Wop u ν) := fun μ ν hμν hn φ => by
    funext x
    rw [Wop_swap, hf x μ ν hμν, s01, if_neg, one_mul]
    rintro ⟨h | h, -⟩
    · exact hn h
    · rw [h.1, h.2] at hμν; exact absurd hμν (by decide)
  choose A hA using round_Wop u
  have h1 : ∀ μ ν : Fin 4, μ < ν → ¬ (μ = 0 ∧ ν = 1) → turnW μ = 1 → A μ * A ν = A ν * A μ := fun μ ν hμν hn hμ => by
    have h := hol_pair hA (hcom μ ν hμν hn)
    rw [hμ] at h
    simpa using h
  obtain ⟨c, hc2, hc3⟩ := quat_pair (hol_23 (hol_pair hA (hcom 2 3 (by decide) (by decide))))
  have hA0 := pm_of_comm hc2 hc3 (h1 0 2 (by decide) (by decide) rfl) (h1 0 3 (by decide) (by decide) rfl)
  -- the sign met on the way round both long directions
  set w : BX t a l → SUN 2 := fun x => if wall 1 x then negOne else 1 with hw
  have hwc : ∀ x g, w x * g = g * w x := fun x g => by simp only [hw]; split_ifs <;> simp [negOne_central]
  have hsc : ∀ (x : BX t a l) g, s01 x 0 1 * g = g * s01 x 0 1 := fun x g => by unfold s01; split_ifs <;> simp [negOne_central]
  have r1 : ∀ φ x, (Wop u 0)^[t] (Wop u 1 φ) x = w x * Wop u 1 ((Wop u 0)^[t] φ) x := fun φ x => by
    rw [sign_round (frm_Wop u 0) hsc (fun φ x => by rw [Wop_swap, hf x 0 1 (by decide)]) t φ x]
    congr 1
    refine sg_wall (n := t) (p := fun x : BX t a l => x.1) (ρ := shf t a l 0) (fun _ => rfl) (w := w) (fun _ => rfl) (fun x => ?_) x
    show (if ((0 = 0 ∧ 1 = 1) ∨ _) ∧ wall 0 x ∧ wall 1 x then negOne else 1) = if wall 0 x then (if wall 1 x then negOne else 1) else 1
    by_cases a0 : wall 0 x <;> by_cases a1 : wall 1 x <;> simp [a0, a1]
  have r2 : ∀ φ x, Wop u 1 ((Wop u 0)^[t] φ) x = w x * (Wop u 0)^[t] (Wop u 1 φ) x := fun φ x => by
    rw [r1, ← mul_assoc]
    have : w x * w x = 1 := by simp only [hw]; split_ifs <;> simp [negOne_sq]
    rw [this, one_mul]
  have r3 := sign_round (P := Wop u 1) (Q := (Wop u 0)^[t]) (frm_Wop u 1) hwc r2 a (fun _ => 1) org
  have r4 : sg w (shf t a l 1) a (org : BX t a l) = negOne :=
    sg_wall (n := a) (p := fun x : BX t a l => x.2.1) (ρ := shf t a l 1) (fun _ => rfl) (w := fun _ => negOne) (fun _ => rfl) (fun _ => rfl) org
  rw [r4] at r3
  have b0 : ∀ φ : BX t a l → SUN 2, (Wop u 0)^[t] φ org = A 0 * φ org := fun φ => (hA 0 φ).trans (by rw [show turnW 0 = 1 from rfl, inv_one, mul_one])
  have b1 : ∀ φ : BX t a l → SUN 2, (Wop u 1)^[a] φ org = A 1 * φ org := fun φ => (hA 1 φ).trans (by rw [show turnW 1 = 1 from rfl, inv_one, mul_one])
  rw [b1, b0, b0, b1, mul_one, mul_one] at r3
  have r5 : A 1 * A 0 = A 0 * A 1 := by rcases hA0 with h | h <;> rw [h] <;> simp [negOne_central]
  rw [r5] at r3
  exact negOne_ne (mul_right_cancel (b := A 0 * A 1) (by rw [one_mul]; exact r3.symm))

/-! ## Rigidity and the gap -/

omit [NeZero t] [NeZero a] [NeZero l] in
theorem bW_off {μ : Fin 4} {x : BX t a l} (h : ¬ wall μ x) : bW μ x = 1 := if_neg h
omit [NeZero t] [NeZero a] [NeZero l] in
theorem bW_on {μ : Fin 4} {x : BX t a l} (h : wall μ x) : bW μ x = turnW μ := if_pos h

/-- **The gauge symmetries of the flat field are `±1`.** -/
theorem bg_rigid : (bg t a l).Rigid := fun g hg => by
  have h1 : ∀ μ x, bW μ x * g (shf t a l μ x) * (bW μ x)⁻¹ = g x := fun μ x => congrFun (hg μ) x
  have hoff : ∀ μ x, ¬ wall μ x → g (shf t a l μ x) = g x := fun μ x h => by have := h1 μ x; rw [bW_off h] at this; simpa using this
  have hcon : ∀ x, g x = g org := fun x => by
    obtain ⟨i, j, k, m⟩ := x
    have e0 := line_const (f := fun i => g (i, j, k, m)) (fun i hi => hoff 0 (i, j, k, m) hi) i
    have e1 := line_const (f := fun j => g (0, j, k, m)) (fun j hj => hoff 1 (0, j, k, m) hj) j
    have e2 := line_const (f := fun k => g (0, 0, k, m)) (fun k hk => hoff 2 (0, 0, k, m) hk) k
    have e3 := line_const (f := fun m => g (0, 0, 0, m)) (fun m hm => hoff 3 (0, 0, 0, m) hm) m
    exact e0.trans (e1.trans (e2.trans e3))
  obtain ⟨i, hi⟩ : ∃ i : Fin l, lastPt i := ⟨⟨l - 1, by have := NeZero.pos l; omega⟩, by unfold lastPt; have := NeZero.pos l; simp only; omega⟩
  have k2 := h1 2 (0, 0, i, 0)
  rw [bW_on (show wall 2 ((0, 0, i, 0) : BX t a l) from hi), hcon, hcon (0, 0, i, 0), mul_inv_eq_iff_eq_mul] at k2
  have k3 := h1 3 (0, 0, 0, i)
  rw [bW_on (show wall 3 ((0, 0, 0, i) : BX t a l) from hi), hcon, hcon (0, 0, 0, i), mul_inv_eq_iff_eq_mul] at k3
  rcases central_units k2.symm k3.symm with h | h
  · left; funext x; show qu (g x) = 1; rw [hcon, h, qu_one]
  · right; funext x; show qu (g x) = -1; rw [hcon, h, qu_negOne]

/-- A turned circle: what comes back turned is seen by the steps. -/
theorem line_turn {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] (R : V → V) (hR : ∀ v w, ‖R v - R w‖ = ‖v - w‖) (f : Fin n → V) (j : Fin n) :
    ‖R (f j) - f j‖ ^ 2 ≤ n * ∑ i, ‖(if lastPt i then R (f (finRotate n i)) else f (finRotate n i)) - f i‖ ^ 2 := by
  set d : Fin n → V := fun i => (if lastPt i then R (f (finRotate n i)) else f (finRotate n i)) - f i with hd
  -- steps before `j` and steps from `j`
  have h1 : ∀ (k : ℕ) (hk : k < n), ‖f ⟨k, hk⟩ - f 0‖ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), ‖d i‖ := fun k => by
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hl : ¬ lastPt (⟨k, by omega⟩ : Fin n) := by unfold lastPt; simp only; omega
      have e : finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := Fin.ext (rot_val hl)
      have hdk : d ⟨k, by omega⟩ = f ⟨k + 1, hk⟩ - f ⟨k, by omega⟩ := by simp only [hd]; rw [if_neg hl, e]
      have hs : Finset.univ.filter (fun i : Fin n => (i : ℕ) < k + 1) = insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hs, Finset.sum_insert (by simp), hdk]
      calc _ = ‖(f ⟨k + 1, hk⟩ - f ⟨k, by omega⟩) + (f ⟨k, by omega⟩ - f 0)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (ih _))
  have h2 : ∀ (m k : ℕ) (hk : k < n), k + m + 1 = n → ‖R (f 0) - f ⟨k, hk⟩‖ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)), ‖d i‖ := fun m => by
    induction m with
    | zero =>
      intro k hk hkn
      have hl : lastPt (⟨k, hk⟩ : Fin n) := by unfold lastPt; simp only; omega
      have e : finRotate n ⟨k, hk⟩ = 0 := Fin.ext (rot_last hl)
      have hdk : d ⟨k, hk⟩ = R (f 0) - f ⟨k, hk⟩ := by simp only [hd]; rw [if_pos hl, e]
      rw [← hdk]
      exact Finset.single_le_sum (f := fun i => ‖d i‖) (fun i _ => norm_nonneg _) (by simp)
    | succ m ih =>
      intro k hk hkn
      have hl : ¬ lastPt (⟨k, hk⟩ : Fin n) := by unfold lastPt; simp only; omega
      have hk1 : k + 1 < n := by omega
      have e : finRotate n ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := Fin.ext (rot_val hl)
      have hdk : d ⟨k, hk⟩ = f ⟨k + 1, hk1⟩ - f ⟨k, hk⟩ := by simp only [hd]; rw [if_neg hl, e]
      have hs : Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)) = insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => k + 1 ≤ (i : ℕ)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hs, Finset.sum_insert (by simp), hdk]
      calc _ = ‖(f ⟨k + 1, hk1⟩ - f ⟨k, hk⟩) + (R (f 0) - f ⟨k + 1, hk1⟩)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (ih _ _ (by omega)))
  have h3 : ‖R (f j) - f j‖ ≤ ∑ i, ‖d i‖ := by
    have a1 : ‖R (f j) - R (f 0)‖ ≤ _ := (hR _ _).le.trans (h1 j j.2)
    have a2 := h2 (n - j - 1) j j.2 (by have := j.2; omega)
    have e : ∑ i, ‖d i‖ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), ‖d i‖ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => (j : ℕ) ≤ (i : ℕ)), ‖d i‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < j)]
      simp only [not_lt]
    rw [e]
    calc ‖R (f j) - f j‖ = ‖(R (f j) - R (f 0)) + (R (f 0) - f j)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add a1 a2)
  calc ‖R (f j) - f j‖ ^ 2 ≤ (∑ i, ‖d i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ ≤ (Finset.univ.card : ℝ) * ∑ i, ‖d i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [Finset.card_univ, Fintype.card_fin]

/-- An imaginary quaternion turned by `i` and by `j`: together they see all of it. -/
theorem turn_sees {v : ℍ[ℝ]} (hv : v.re = 0) : 4 * ‖v‖ ^ 2 ≤ ‖qu eI * v * star (qu eI) - v‖ ^ 2 + ‖qu eJ * v * star (qu eJ) - v‖ ^ 2 := by
  have n1 : ∀ w : ℍ[ℝ], ‖w‖ ^ 2 = w.re ^ 2 + w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 := fun w => by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  -- the same with the turn moved to the right
  have m1 : ∀ g : SUN 2, ‖qu g * v * star (qu g) - v‖ = ‖qu g * v - v * qu g‖ := fun g => by
    have e : qu g * v - v * qu g = (qu g * v * star (qu g) - v) * qu g := by rw [sub_mul, mul_assoc (qu g * v), Bg.star_qu_mul, mul_one]
    rw [e, norm_mul, norm_qu, mul_one]
  obtain ⟨a0, a1, a2, a3⟩ := cI
  obtain ⟨b0, b1, b2, b3⟩ := cJ
  have i0 : (qu eI).re = 0 := a0
  have i1 : (qu eI).imI = 1 := a1
  have i2 : (qu eI).imJ = 0 := a2
  have i3 : (qu eI).imK = 0 := by show -RH.SharedLink.c3 eI = 0; rw [a3, neg_zero]
  have j0 : (qu eJ).re = 0 := b0
  have j1 : (qu eJ).imI = 0 := b1
  have j2 : (qu eJ).imJ = 1 := b2
  have j3 : (qu eJ).imK = 0 := by show -RH.SharedLink.c3 eJ = 0; rw [b3, neg_zero]
  rw [m1, m1, n1 v, n1 (_ - _), n1 (_ - _)]
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, i0, i1, i2, i3, j0, j1, j2, j3, hv]
  nlinarith [sq_nonneg v.imK, sq_nonneg v.imI, sq_nonneg v.imJ]

theorem turn_iso (g : SUN 2) (v w : ℍ[ℝ]) : ‖qu g * v * star (qu g) - qu g * w * star (qu g)‖ = ‖v - w‖ := by
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_star, norm_qu, one_mul, mul_one]

/-- **The gap of the flat twisted field is at least `4/l²`**, whatever the long sides. -/
theorem bg_gapped : (bg t a l).Gapped (4 / (l : ℝ) ^ 2) := fun f hf => by
  have hl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast NeZero.pos l
  have hTL : ∀ μ x, (bg t a l).TL μ f x = qu (bW μ x) * f (shf t a l μ x) * star (qu (bW μ x)) := fun μ x => rfl
  -- the third direction
  have e2 : ∀ (p : Fin t) (q : Fin a) (m : Fin l) (j : Fin l), ‖qu eI * f (p, q, j, m) * star (qu eI) - f (p, q, j, m)‖ ^ 2 ≤ l * ∑ i, ‖(bg t a l).TL 2 f (p, q, i, m) - f (p, q, i, m)‖ ^ 2 := fun p q m j => by
    refine (line_turn (fun v => qu eI * v * star (qu eI)) (turn_iso eI) (fun i => f (p, q, i, m)) j).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hTL]
    by_cases hi : lastPt i
    · rw [if_pos hi, bW_on (show wall 2 ((p, q, i, m) : BX t a l) from hi)]; rfl
    · rw [if_neg hi, bW_off (show ¬ wall 2 ((p, q, i, m) : BX t a l) from hi), qu_one, one_mul, star_one, mul_one]; rfl
  have e3 : ∀ (p : Fin t) (q : Fin a) (k : Fin l) (j : Fin l), ‖qu eJ * f (p, q, k, j) * star (qu eJ) - f (p, q, k, j)‖ ^ 2 ≤ l * ∑ i, ‖(bg t a l).TL 3 f (p, q, k, i) - f (p, q, k, i)‖ ^ 2 := fun p q k j => by
    refine (line_turn (fun v => qu eJ * v * star (qu eJ)) (turn_iso eJ) (fun i => f (p, q, k, i)) j).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hTL]
    by_cases hi : lastPt i
    · rw [if_pos hi, bW_on (show wall 3 ((p, q, k, i) : BX t a l) from hi)]; rfl
    · rw [if_neg hi, bW_off (show ¬ wall 3 ((p, q, k, i) : BX t a l) from hi), qu_one, one_mul, star_one, mul_one]; rfl
  have s2 : ∑ x : BX t a l, ‖qu eI * f x * star (qu eI) - f x‖ ^ 2 ≤ l ^ 2 * Bg.ip ((bg t a l).TL 2 f - f) ((bg t a l).TL 2 f - f) := by
    rw [Bg.ip_self]
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    refine (le_of_eq Finset.sum_comm).trans (le_trans ?_ (le_of_eq Finset.sum_comm))
    refine Finset.sum_le_sum fun m _ => ?_
    refine (Finset.sum_le_sum fun j _ => e2 p q m j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc, ← sq]
    rfl
  have s3 : ∑ x : BX t a l, ‖qu eJ * f x * star (qu eJ) - f x‖ ^ 2 ≤ l ^ 2 * Bg.ip ((bg t a l).TL 3 f - f) ((bg t a l).TL 3 f - f) := by
    rw [Bg.ip_self]
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ => ?_
    refine (Finset.sum_le_sum fun j _ => e3 p q k j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc, ← sq]
    rfl
  have s4 : 4 * Bg.ip f f ≤ ∑ x : BX t a l, ‖qu eI * f x * star (qu eI) - f x‖ ^ 2 + ∑ x : BX t a l, ‖qu eJ * f x * star (qu eJ) - f x‖ ^ 2 := by
    rw [Bg.ip_self, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => turn_sees (hf x)
  have h0 := Bg.ip_nonneg ((bg t a l).TL 0 f - f)
  have h1 := Bg.ip_nonneg ((bg t a l).TL 1 f - f)
  rw [Fin.sum_univ_four, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 (sq_nonneg (l : ℝ)), mul_nonneg h1 (sq_nonneg (l : ℝ))]

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.bg_zeros
#print axioms RH.TwistedTorus.no_flat
#print axioms RH.TwistedTorus.bg_rigid
#print axioms RH.TwistedTorus.bg_gapped
