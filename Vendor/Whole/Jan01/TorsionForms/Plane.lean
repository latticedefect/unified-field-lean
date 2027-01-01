import Vendor.Whole.Jan01.TorsionForms.Tensors
import Vendor.Whole.Jan01.TorsionForms.Turned

/-!
# What a law in four dimensions says of torsion

The data on three directions are now three things: the frame `x i`, the torsion `t i j` (a vector for two directions: the step by which a small loop fails to close) and the curvature `y i j`. Two kinds of law read them, each a form on three directions, each turning with the frame under special relativity:

* `FrameLaw`: a number for each direction of the frame. **`frame_blind`**: it does not read the torsion at all. Nothing of this was asked.
* `PlaneLaw`: a number for each plane of the frame. **`plane_only`**: it reads the torsion and nothing else.

`Detect.lean` has the rest: such a law is zero only without torsion.

**In plain words.** A direction of the frame, a direction of space-time and a step are three directions, and special relativity keeps nothing with an odd number of them. A plane, a direction and a step are four: there are two such numbers, `β` and `γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.FromSymmetry

/-- A vector with four components. -/
abbrev Vec4 := Fin 4 → ℝ

/-- A reading of three directions: the frame, the torsion and the curvature. -/
abbrev ReadT := (Fin 3 → Vec4) → (Fin 3 → Fin 3 → Vec4) → (Fin 3 → Fin 3 → Mat 4) → ℝ

/-- **It is a form.** -/
def IsFormT (F : ReadT) : Prop := ∀ (e : Fin 4 → Vec4) (Θ : Fin 4 → Fin 4 → Vec4) (Ω : Fin 4 → Fin 4 → Mat 4), (∀ i j, Θ j i = -Θ i j) → (∀ i j, Ω j i = -Ω i j) → (∀ i j, (Ω i j)ᵀ = -Ω i j) →
  ∃ A : (Fin 4 → ℝ) [⋀^Fin 3]→ₗ[ℝ] ℝ, ∀ v, F (pullX e v) (pullY Θ v) (pullY Ω v) = A v

/-- A law with a number for each direction of the frame. -/
abbrev FrameLaw := Fin 4 → ReadT

/-- A law with a number for each plane of the frame. -/
abbrev PlaneLaw := Fin 4 → Fin 4 → ReadT

/-- The law turns with the frame. -/
def TurnsF (Φ : FrameLaw) (M : Mat 4) : Prop := ∀ a x t y, Skew t → Skew y → (∀ i j, (y i j)ᵀ = -y i j) →
  ∑ b, M b a * Φ b (fun i => M *ᵥ x i) (fun i j => M *ᵥ t i j) (fun i j => M * y i j * Mᵀ) = Φ a x t y

def TurnsP (B : PlaneLaw) (M : Mat 4) : Prop := ∀ a b x t y, Skew t → Skew y → (∀ i j, (y i j)ᵀ = -y i j) →
  ∑ p, ∑ q, M p a * M q b * B p q (fun i => M *ᵥ x i) (fun i j => M *ᵥ t i j) (fun i j => M * y i j * Mᵀ) = B a b x t y

/-! ## Three directions -/

section Three

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {F : Reading 3 Vec4 W}

/-- One value, on the last two directions. -/
def prt (w : W) : Fin 3 → Fin 3 → W := ![![0, 0, 0], ![0, 0, w], ![0, -w, 0]]

theorem prt_skew (w : W) : Skew (prt w) := fun i j => by fin_cases i <;> fin_cases j <;> simp [prt]

/-- One direction against one value. -/
def P1 (F : Reading 3 Vec4 W) (u : Vec4) (w : W) : ℝ := F ![u, 0, 0] (prt w)

variable (hF : Form F)
include hF

theorem P1_left (u u' : Vec4) (w : W) (s t : ℝ) : P1 F (s • u + t • u') w = s * P1 F u w + t * P1 F u' w := by
  have := hF.row ![0, 0, 0] (prt w) (prt_skew w) 0 u u' 0 0 s t
  have a : ∀ u : Vec4, Function.update (![0, 0, 0] : Fin 3 → Vec4) 0 u = ![u, 0, 0] := fun u => by funext i; fin_cases i <;> rfl
  have b : setY (prt w) 0 0 = prt w := by funext i j; fin_cases i <;> fin_cases j <;> simp [setY, prt]
  rw [smul_zero, smul_zero, add_zero, a, a, a, b] at this; exact this

theorem P1_right (u : Vec4) (w w' : W) (s t : ℝ) : P1 F u (s • w + t • w') = s * P1 F u w + t * P1 F u w' := by
  have := hF.row ![u, 0, 0] (prt (0 : W)) (prt_skew 0) 1 0 0 ![0, 0, w] ![0, 0, w'] s t
  have a : Function.update (![u, 0, 0] : Fin 3 → Vec4) 1 0 = ![u, 0, 0] := by funext i; fin_cases i <;> rfl
  have b : ∀ w : W, setY (prt (0 : W)) 1 ![0, 0, w] = prt w := fun w => by funext i j; fin_cases i <;> fin_cases j <;> simp [setY, prt]
  have c : s • (![0, 0, w] : Fin 3 → W) + t • ![0, 0, w'] = ![0, 0, s • w + t • w'] := by funext i; fin_cases i <;> simp
  rw [smul_zero, smul_zero, add_zero, a, c, b, b, b] at this; exact this

/-- As a linear map of the value. -/
def P1L (u : Vec4) : W →ₗ[ℝ] ℝ where
  toFun := P1 F u
  map_add' w w' := by have := P1_right hF u w w' 1 1; simpa using this
  map_smul' t w := by have := P1_right hF u w 0 t 0; simpa using this

/-- **A form on three directions**: a part that reads only the frame, and a part for each direction. -/
theorem form_three (x : Fin 3 → Vec4) {y : Fin 3 → Fin 3 → W} (hy : Skew y) : F x y = F x 0 + P1 F (x 0) (y 1 2) + P1 F (x 1) (y 2 0) + P1 F (x 2) (y 0 1) := by
  have hr := hF.row
  have r1 : ∀ (u : Vec4) (w : W), F ![0, 0, u] ![![0, w, 0], ![-w, 0, 0], ![0, 0, 0]] = P1 F u w := fun u w => by
    have := hF.perm ![u, 0, 0] (prt_skew w) (finRotate 3)
    rw [show (Equiv.Perm.sign (finRotate 3)) = 1 by decide] at this
    rw [Units.val_one, Int.cast_one, one_mul] at this
    rw [P1, ← this]; congr 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> rfl
  have r2 : ∀ (u : Vec4) (w : W), F ![0, u, 0] ![![0, 0, -w], ![0, 0, 0], ![w, 0, 0]] = P1 F u w := fun u w => by
    have := hF.perm ![u, 0, 0] (prt_skew w) (finRotate 3 * finRotate 3)
    rw [show (Equiv.Perm.sign (finRotate 3 * finRotate 3)) = 1 by decide] at this
    rw [Units.val_one, Int.cast_one, one_mul] at this
    rw [P1, ← this]; congr 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> rfl
  have a0 : F (joinX x 0 0) (joinY y 0 0) = F x 0 + P1 F (x 0) (y 1 2) := by
    have e1 : joinX x 0 0 = x := by funext i; fin_cases i <;> simp [joinX]
    have e2 : joinY y 0 0 = prt (y 1 2) := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [joinY, prt, hy.diag]
      exact hy 1 2
    rw [e1, e2, hr.split x (prt_skew _) 1, Fin.sum_univ_three]
    have b0 : F (joinX x 1 0) (joinY (prt (y 1 2)) 1 0) = 0 := hr.zero' (joinY_skew (prt_skew _) 1 0) (i := 0) (by simp [joinX]) fun k => by fin_cases k <;> simp [joinY, prt]
    have b1 : joinX x 1 1 = x := by funext i; fin_cases i <;> simp [joinX]
    have b2 : joinY (prt (y 1 2)) 1 1 = 0 := by funext i j; fin_cases i <;> fin_cases j <;> simp [joinY, prt]
    have b3 : joinX x 1 2 = ![x 0, 0, 0] := by funext i; fin_cases i <;> simp [joinX]
    have b4 : joinY (prt (y 1 2)) 1 2 = prt (y 1 2) := by funext i j; fin_cases i <;> fin_cases j <;> simp [joinY, prt]
    rw [b0, b1, b2, b3, b4, zero_add]; rfl
  have a1 : F (joinX x 0 1) (joinY y 0 1) = P1 F (x 2) (y 0 1) := by
    rw [← r1]; congr 1
    · funext i; fin_cases i <;> simp [joinX]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [joinY, hy.diag]
      exact hy 0 1
  have a2 : F (joinX x 0 2) (joinY y 0 2) = P1 F (x 1) (y 2 0) := by
    rw [← r2]; congr 1
    · funext i; fin_cases i <;> simp [joinX]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [joinY, hy.diag]
      exact hy 2 0
  rw [hr.split x hy 0, Fin.sum_univ_three, a0, a1, a2]; ring

end Three

/-! ## Numbers made of vectors -/

section Build

variable {k : ℕ}

def mkL (f : (Fin k → Vec4) → ℝ) (h : ∀ V i p q (s t : ℝ), f (Function.update V i (s • p + t • q)) = s * f (Function.update V i p) + t * f (Function.update V i q)) : MultilinearMap ℝ (fun _ : Fin k => Vec4) ℝ :=
  MultilinearMap.mk' f (fun V i p q => by have := h V i p q 1 1; simpa using this) fun V i t p => by have := h V i p 0 t 0; simpa using this

end Build

/-- A turning, turned. -/
def conjS (M : Mat 4) (w : Sk 4) : Sk 4 := ⟨M * w.1 * Mᵀ, by
  show _ᵀ = -_; rw [transpose_mul, transpose_mul, transpose_transpose, show w.1ᵀ = -w.1 from w.2]; simp [Matrix.mul_assoc]⟩

theorem conjS_hw (M : Mat 4) (u v : Vec4) : conjS M (hw u v) = hw (M *ᵥ u) (M *ᵥ v) := by
  have e : ∀ u v : Vec4, (hw u v).1 = (1 / 2 : ℝ) • (vecMulVec u v - vecMulVec v u) := fun u v => by ext a b; show 1 / 2 * (u a * v b - u b * v a) = 1 / 2 * (u a * v b - v a * u b); ring
  refine Subtype.ext ?_
  show M * (hw u v).1 * Mᵀ = _
  rw [e, e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, vecMul_transpose]

/-- Torsion and curvature together. -/
abbrev WT := Vec4 × Sk 4

def toW (F : ReadT) : Reading 3 Vec4 WT := fun x w => F x (fun i j => (w i j).1) fun i j => (w i j).2.1

theorem toW_form {F : ReadT} (h : IsFormT F) : Form (toW F) := fun e Ω hΩ => by
  obtain ⟨A, hA⟩ := h e (fun i j => (Ω i j).1) (fun i j => (Ω i j).2.1) (fun i j => congrArg Prod.fst (hΩ i j)) (fun i j => congrArg (fun w : WT => w.2.1) (hΩ i j)) fun i j => (Ω i j).2.2
  refine ⟨A, fun v => ?_⟩
  rw [← hA]; show F _ _ _ = _
  congr 1

def actW (M : Mat 4) (w : WT) : WT := (M *ᵥ w.1, conjS M w.2)

/-- Turned data of one direction and one value. -/
theorem act_P1 (F : ReadT) (M : Mat 4) (u : Vec4) (w : WT) : P1 (toW F) (M *ᵥ u) (actW M w) =
    F (fun i => M *ᵥ (![u, 0, 0] : Fin 3 → Vec4) i) (fun i j => M *ᵥ (prt w i j).1) fun i j => M * (prt w i j).2.1 * Mᵀ := by
  show F _ _ _ = _
  congr 1
  · funext i; fin_cases i <;> simp
  · funext i j; fin_cases i <;> fin_cases j <;> simp [prt, actW, mulVec_neg]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [prt, actW, conjS]

theorem prt_fst (w : WT) : Skew fun i j => (prt w i j).1 := fun i j => congrArg Prod.fst (prt_skew w i j)
theorem prt_snd (w : WT) : Skew fun i j => (prt w i j).2.1 := fun i j => congrArg (fun w : WT => w.2.1) (prt_skew w i j)

/-! ## The law of the frame does not read torsion -/

section Frame

variable {i₀ : Fin 4} {Φ : FrameLaw} (hF : ∀ a, IsFormT (Φ a)) (hT : ∀ M ∈ Lorentz i₀, TurnsF Φ M)
include hF

/-- The direction of the frame, one direction and one step. -/
def L3 : MultilinearMap ℝ (fun _ : Fin 3 => Vec4) ℝ := mkL (fun V => ∑ a, V 0 a * P1 (toW (Φ a)) (V 1) (V 2, 0)) fun V i p q s t => by
  have l := fun a u u' w => P1_left (toW_form (hF a)) u u' w s t
  have r := fun a u (w w' : WT) => P1_right (toW_form (hF a)) u w w' s t
  have r' : ∀ a u (p q : Vec4), P1 (toW (Φ a)) u (s • p + t • q, 0) = s * P1 (toW (Φ a)) u (p, 0) + t * P1 (toW (Φ a)) u (q, 0) := fun a u p q => by rw [← r]; congr 1; simp
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  fin_cases i
  · simp [Function.update]; ring
  · simp [Function.update, l]; ring
  · simp [Function.update, r']; ring

include hT

theorem L3_kept : KeptL i₀ (L3 hF) := fun M hM V => by
  show ∑ b, (M *ᵥ V 0) b * P1 (toW (Φ b)) (M *ᵥ V 1) (M *ᵥ V 2, 0) = ∑ a, V 0 a * P1 (toW (Φ a)) (V 1) (V 2, 0)
  have t := fun a => hT M hM a ![V 1, 0, 0] (fun i j => (prt ((V 2, 0) : WT) i j).1) (fun i j => (prt ((V 2, 0) : WT) i j).2.1) (prt_fst _) (prt_snd _) fun i j => (prt ((V 2, 0) : WT) i j).2.2
  have z : actW M (V 2, 0) = (M *ᵥ V 2, 0) := by refine Prod.ext rfl (Subtype.ext ?_); show M * 0 * Mᵀ = 0; simp
  have t' : ∀ a, ∑ b, M b a * P1 (toW (Φ b)) (M *ᵥ V 1) (M *ᵥ V 2, 0) = P1 (toW (Φ a)) (V 1) (V 2, 0) := fun a => by
    rw [← z]; simp only [act_P1]; exact t a
  simp only [← t', mul_sum, mulVec, dotProduct, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- **The law of the frame does not read the torsion.** -/
theorem frame_blind (a : Fin 4) (x : Fin 3 → Vec4) {t : Fin 3 → Fin 3 → Vec4} (ht : Skew t) {y : Fin 3 → Fin 3 → Mat 4} (hy : Skew y) (hs : ∀ i j, (y i j)ᵀ = -y i j) : Φ a x t y = Φ a x 0 y := by
  let w : (Fin 3 → Fin 3 → Vec4) → Fin 3 → Fin 3 → WT := fun t i j => (t i j, ⟨y i j, hs i j⟩)
  have sk : ∀ t, Skew t → Skew (w t) := fun t ht i j => Prod.ext (ht i j) (Subtype.ext (hy i j))
  have z : ∀ u (c : Vec4) (s : Sk 4), P1 (toW (Φ a)) u (c, s) = P1 (toW (Φ a)) u (0, s) := fun u c s => by
    have h := P1_right (toW_form (hF a)) u ((c, 0) : WT) (0, s) 1 1
    have h0 : P1 (toW (Φ a)) u (c, 0) = 0 := by
      have := odd_zero (by decide) (L3_kept hF hT) ![ax a, u, c]
      have e : L3 hF ![ax a, u, c] = P1 (toW (Φ a)) u (c, 0) := by show ∑ b, ax a b * P1 (toW (Φ b)) u (c, 0) = _; simp [ax]
      rw [← e, this]
    rw [h0] at h; simpa using h
  have k : ∀ t, Skew t → Φ a x t y = toW (Φ a) x (w t) := fun t _ => rfl
  rw [k t ht, k 0 (fun i j => by simp), form_three (toW_form (hF a)) x (sk t ht), form_three (toW_form (hF a)) x (sk 0 fun i j => by simp)]
  simp only [w]
  rw [z _ (t 1 2), z _ (t 2 0), z _ (t 0 1)]; rfl

end Frame

/-! ## The law of the plane reads only torsion -/

section Plane

variable {i₀ : Fin 4} {B : PlaneLaw} (hF : ∀ a b, IsFormT (B a b)) (hT : ∀ M ∈ Lorentz i₀, TurnsP B M)
include hF

/-- A plane, a direction and a step. -/
def L4 : MultilinearMap ℝ (fun _ : Fin 4 => Vec4) ℝ := mkL (fun V => ∑ a, ∑ b, V 0 a * V 1 b * P1 (toW (B a b)) (V 2) (V 3, 0)) fun V i p q s t => by
  have l := fun a b u u' w => P1_left (toW_form (hF a b)) u u' w s t
  have r := fun a b u (w w' : WT) => P1_right (toW_form (hF a b)) u w w' s t
  have r' : ∀ a b u (p q : Vec4), P1 (toW (B a b)) u (s • p + t • q, 0) = s * P1 (toW (B a b)) u (p, 0) + t * P1 (toW (B a b)) u (q, 0) := fun a b u p q => by rw [← r]; congr 1; simp
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  fin_cases i
  · simp [Function.update]; ring
  · simp [Function.update]; ring
  · simp [Function.update, l]; ring
  · simp [Function.update, r']; ring

/-- A plane, a direction and a turning. -/
def L5 : MultilinearMap ℝ (fun _ : Fin 5 => Vec4) ℝ := mkL (fun V => ∑ a, ∑ b, V 0 a * V 1 b * P1 (toW (B a b)) (V 2) (0, hw (V 3) (V 4))) fun V i p q s t => by
  have l := fun a b u u' w => P1_left (toW_form (hF a b)) u u' w s t
  have r := fun a b u (w w' : WT) => P1_right (toW_form (hF a b)) u w w' s t
  have e1 : ∀ p q v : Vec4, ((0, hw (s • p + t • q) v) : WT) = s • (0, hw p v) + t • (0, hw q v) := fun p q v => by
    refine Prod.ext (by simp) (hw_ext fun a b => ?_)
    show _ = s * (hw p v).1 a b + t * (hw q v).1 a b
    simp only [hw_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : ∀ p q v : Vec4, ((0, hw v (s • p + t • q)) : WT) = s • (0, hw v p) + t • (0, hw v q) := fun p q v => by
    refine Prod.ext (by simp) (hw_ext fun a b => ?_)
    show _ = s * (hw v p).1 a b + t * (hw v q).1 a b
    simp only [hw_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have r1 : ∀ a b u (p q v : Vec4), P1 (toW (B a b)) u (0, hw (s • p + t • q) v) = s * P1 (toW (B a b)) u (0, hw p v) + t * P1 (toW (B a b)) u (0, hw q v) := fun a b u p q v => by rw [e1, r]
  have r2 : ∀ a b u (p q v : Vec4), P1 (toW (B a b)) u (0, hw v (s • p + t • q)) = s * P1 (toW (B a b)) u (0, hw v p) + t * P1 (toW (B a b)) u (0, hw v q) := fun a b u p q v => by rw [e2, r]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  fin_cases i
  · simp [Function.update]; ring
  · simp [Function.update]; ring
  · simp [Function.update, l]; ring
  · simp [Function.update, r1]; ring
  · simp [Function.update, r2]; ring

/-- A plane and three directions. -/
def X5 : MultilinearMap ℝ (fun _ : Fin 5 => Vec4) ℝ := mkL (fun V => ∑ a, ∑ b, V 0 a * V 1 b * toW (B a b) ![V 2, V 3, V 4] 0) fun V i p q s t => by
  have z : ∀ i : Fin 3, setY (0 : Fin 3 → Fin 3 → WT) i 0 = 0 := fun i => by funext j k; simp [setY]
  have r := fun a b (x : Fin 3 → Vec4) i p q => (toW_form (hF a b)).row x 0 (fun i j => by simp) i p q 0 0 s t
  simp only [smul_zero, add_zero, z] at r
  have r0 := fun a b (u v p q : Vec4) => r a b ![0, u, v] 0 p q
  have r1 := fun a b (u v p q : Vec4) => r a b ![u, 0, v] 1 p q
  have r2 := fun a b (u v p q : Vec4) => r a b ![u, v, 0] 2 p q
  have u0 : ∀ u v p : Vec4, Function.update (![0, u, v] : Fin 3 → Vec4) 0 p = ![p, u, v] := fun u v p => by funext i; fin_cases i <;> rfl
  have u1 : ∀ u v p : Vec4, Function.update (![u, 0, v] : Fin 3 → Vec4) 1 p = ![u, p, v] := fun u v p => by funext i; fin_cases i <;> rfl
  have u2 : ∀ u v p : Vec4, Function.update (![u, v, 0] : Fin 3 → Vec4) 2 p = ![u, v, p] := fun u v p => by funext i; fin_cases i <;> rfl
  simp only [u0] at r0; simp only [u1] at r1; simp only [u2] at r2
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  fin_cases i
  · simp [Function.update]; ring
  · simp [Function.update]; ring
  · simp only [Function.update]; simp [r0]; ring
  · simp only [Function.update]; simp [r1]; ring
  · simp only [Function.update]; simp [r2]; ring

include hT

theorem plane_sum {M : Mat 4} (u v : Vec4) (f g : Fin 4 → Fin 4 → ℝ) (h : ∀ a b, ∑ p, ∑ q, M p a * M q b * f p q = g a b) : ∑ p, ∑ q, (M *ᵥ u) p * (M *ᵥ v) q * f p q = ∑ a, ∑ b, u a * v b * g a b := by
  simp only [← h, mulVec, dotProduct, sum_mul, mul_sum]
  calc _ = ∑ p, ∑ q, ∑ a, ∑ b, u a * v b * (M p a * M q b * f p q) := sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
            rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = ∑ p, ∑ a, ∑ q, ∑ b, u a * v b * (M p a * M q b * f p q) := sum_congr rfl fun p _ => sum_comm
    _ = ∑ a, ∑ p, ∑ q, ∑ b, u a * v b * (M p a * M q b * f p q) := sum_comm
    _ = ∑ a, ∑ p, ∑ b, ∑ q, u a * v b * (M p a * M q b * f p q) := sum_congr rfl fun a _ => sum_congr rfl fun p _ => sum_comm
    _ = _ := sum_congr rfl fun a _ => sum_comm

theorem P1_turn {M : Mat 4} (hM : M ∈ Lorentz i₀) (u : Vec4) (w : WT) (a b : Fin 4) : ∑ p, ∑ q, M p a * M q b * P1 (toW (B p q)) (M *ᵥ u) (actW M w) = P1 (toW (B a b)) u w := by
  simp only [act_P1]
  exact hT M hM a b ![u, 0, 0] (fun i j => (prt w i j).1) (fun i j => (prt w i j).2.1) (prt_fst w) (prt_snd w) fun i j => (prt w i j).2.2

theorem L4_kept : KeptL i₀ (L4 hF) := fun M hM V => by
  have z : actW M (V 3, 0) = (M *ᵥ V 3, 0) := by refine Prod.ext rfl (Subtype.ext ?_); show M * 0 * Mᵀ = 0; simp
  exact plane_sum hF hT (M := M) (V 0) (V 1) (fun p q => P1 (toW (B p q)) (M *ᵥ V 2) (M *ᵥ V 3, 0)) (fun a b => P1 (toW (B a b)) (V 2) (V 3, 0)) fun a b => by rw [← z]; exact P1_turn hF hT hM (V 2) (V 3, 0) a b

theorem L5_kept : KeptL i₀ (L5 hF) := fun M hM V => by
  have z : actW M (0, hw (V 3) (V 4)) = (0, hw (M *ᵥ V 3) (M *ᵥ V 4)) := Prod.ext (mulVec_zero M) (conjS_hw M _ _)
  exact plane_sum hF hT (M := M) (V 0) (V 1) (fun p q => P1 (toW (B p q)) (M *ᵥ V 2) (0, hw (M *ᵥ V 3) (M *ᵥ V 4))) (fun a b => P1 (toW (B a b)) (V 2) (0, hw (V 3) (V 4))) fun a b => by rw [← z]; exact P1_turn hF hT hM (V 2) _ a b

theorem X5_kept : KeptL i₀ (X5 hF) := fun M hM V => by
  refine plane_sum hF hT (M := M) (V 0) (V 1) (fun p q => toW (B p q) ![M *ᵥ V 2, M *ᵥ V 3, M *ᵥ V 4] 0) (fun a b => toW (B a b) ![V 2, V 3, V 4] 0) fun a b => ?_
  have := hT M hM a b ![V 2, V 3, V 4] 0 0 (fun i j => by simp) (fun i j => by simp) fun i j => by simp
  refine Eq.trans (sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_) this
  congr 1
  show B p q _ _ _ = _
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext i j; exact (mulVec_zero M).symm
  · funext i j; simp

/-- **The law of the plane reads the torsion and nothing else**, each direction against the step of the other two. -/
theorem plane_only (a b : Fin 4) (x : Fin 3 → Vec4) {t : Fin 3 → Fin 3 → Vec4} (ht : Skew t) {y : Fin 3 → Fin 3 → Mat 4} (hy : Skew y) (hs : ∀ i j, (y i j)ᵀ = -y i j) :
    B a b x t y = L4 hF ![ax a, ax b, x 0, t 1 2] + L4 hF ![ax a, ax b, x 1, t 2 0] + L4 hF ![ax a, ax b, x 2, t 0 1] := by
  let w : Fin 3 → Fin 3 → WT := fun i j => (t i j, ⟨y i j, hs i j⟩)
  have sk : Skew w := fun i j => Prod.ext (ht i j) (Subtype.ext (hy i j))
  have pick : ∀ f : Fin 4 → Fin 4 → ℝ, ∑ p, ∑ q, ax a p * ax b q * f p q = f a b := fun f => by simp [ax]
  have e4 : ∀ u c, L4 hF ![ax a, ax b, u, c] = P1 (toW (B a b)) u (c, 0) := fun u c => pick fun p q => P1 (toW (B p q)) u (c, 0)
  have e5 : ∀ u c d, P1 (toW (B a b)) u (0, hw c d) = 0 := fun u c d => by
    rw [← pick fun p q => P1 (toW (B p q)) u (0, hw c d)]; exact odd_zero (by decide) (L5_kept hF hT) ![ax a, ax b, u, c, d]
  have ex : ∀ u v z, toW (B a b) ![u, v, z] 0 = 0 := fun u v z => by
    rw [← pick fun p q => toW (B p q) ![u, v, z] 0]; exact odd_zero (by decide) (X5_kept hF hT) ![ax a, ax b, u, v, z]
  have z : ∀ u (c : Vec4) (s : Sk 4), P1 (toW (B a b)) u (c, s) = P1 (toW (B a b)) u (c, 0) := fun u c s => by
    have h := P1_right (toW_form (hF a b)) u ((c, 0) : WT) (0, s) 1 1
    have h0 : P1 (toW (B a b)) u (0, s) = 0 := by
      have e : ((0, s) : WT) = ∑ γ : Fin 4 × Fin 4, s.1 γ.1 γ.2 • ((0, halfTurn γ.1 γ.2) : WT) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]; simp
        · rw [Prod.snd_sum]; exact sk_expand s
      show P1L (toW_form (hF a b)) u (0, s) = 0
      rw [e, map_sum]
      refine sum_eq_zero fun γ _ => ?_
      rw [map_smul]; show _ • P1 (toW (B a b)) u (0, hw (ax γ.1) (ax γ.2)) = 0; rw [e5, smul_zero]
    rw [h0] at h; simpa using h
  show toW (B a b) x w = _
  rw [form_three (toW_form (hF a b)) x sk, show x = ![x 0, x 1, x 2] by funext i; fin_cases i <;> rfl, ex]
  simp only [e4, w]
  rw [z _ (t 1 2), z _ (t 2 0), z _ (t 0 1)]; simp

end Plane

end RH.TorsionForms
