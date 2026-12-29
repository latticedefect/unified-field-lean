import Vendor.Whole.Dec29.TwistedTorus.Quat
import Vendor.Whole.Dec25.ToricCode.FluxSwap

/-!
# Wilson's action round a flat twisted field

`Bg X`: a flat twisted field `b` of `SU(2)` on a finite lattice `X` with four commuting shifts: `b_μ(x) b_ν(x+μ) = s b_ν(x) b_μ(x+ν)`, `s` central signs on the faces.

* `T μ`: the covariant shift `(T_μ g)(x) = b_μ(x) g(x+μ) b_μ(x)⁻¹` of a field of group elements. The four commute: the signs cancel.
* `act`: the action in the variable `u_μ(x) = U_μ(x) b_μ(x)⁻¹`. **`sigZ_eq`**: the twisted partition function `RH.ToricCode.sigZ` is `∫ e^{−β act u}`.
* **`act_eq_sq`**: `act u = ½ ∑ |u_μ · T_μ u_ν − u_ν · T_ν u_μ|²` in the quaternions: a sum of squares of functions of degree two.
* `gact`: the gauge group, `g·u = g u_μ (T_μ g)⁻¹`; it keeps the action (`act_gact`) and Haar measure (`mp_gact`). `flip`: so do central signs that a link shares with its translates across the other directions.

Why it is here: the flat twisted field is the ground state of the twisted box at weak coupling, and in these variables the action has only first derivatives to take there.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory Filter Topology Real StatementsV3 RH.TransferOperator RH.OneBox RH.ToricCode
open scoped Quaternion

/-- **A flat twisted field.** -/
structure Bg (X : Type) where
  τ : Fin 4 → Equiv.Perm X
  comm : ∀ μ ν x, τ μ (τ ν x) = τ ν (τ μ x)
  b : Fin 4 → X → SUN 2
  s : X → Fin 4 → Fin 4 → SUN 2
  sign : FaceSign s
  flat : ∀ x μ ν, b μ x * b ν (τ μ x) = s x μ ν * (b ν x * b μ (τ ν x))

/-- The links of the lattice. -/
abbrev Lk (X : Type) : Type := X → Fin 4 → SUN 2

/-- Haar measure on the links. -/
abbrev lkHaar (X : Type) [Fintype X] : Measure (Lk X) := Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar 2

/-- Haar measure on the gauge transformations. -/
abbrev siteHaar (X : Type) [Fintype X] : Measure (X → SUN 2) := Measure.pi fun _ : X => sunHaar 2

namespace Bg

variable {X : Type} (B : Bg X)

/-- The covariant shift. -/
def T (μ : Fin 4) (g : X → SUN 2) : X → SUN 2 := fun x => B.b μ x * g (B.τ μ x) * (B.b μ x)⁻¹

theorem T_mul (μ : Fin 4) (g h : X → SUN 2) : B.T μ (fun x => g x * h x) = fun x => B.T μ g x * B.T μ h x := by
  funext x; simp only [T]; group

theorem T_inv (μ : Fin 4) (g : X → SUN 2) : B.T μ (fun x => (g x)⁻¹) = fun x => (B.T μ g x)⁻¹ := by
  funext x; simp only [T]; group

theorem T_one (μ : Fin 4) : B.T μ (fun _ => 1) = fun _ => 1 := by
  funext x; simp [T]

/-- **The covariant shifts commute.** -/
theorem T_comm (μ ν : Fin 4) (g : X → SUN 2) : B.T μ (B.T ν g) = B.T ν (B.T μ g) := by
  funext x
  have h := B.flat x μ ν
  have hc := B.sign.central x μ ν
  have e : ∀ v : SUN 2, B.b μ x * (B.b ν (B.τ μ x) * v * (B.b ν (B.τ μ x))⁻¹) * (B.b μ x)⁻¹ =
      (B.b μ x * B.b ν (B.τ μ x)) * v * (B.b μ x * B.b ν (B.τ μ x))⁻¹ := fun v => by group
  have e' : ∀ v : SUN 2, B.b ν x * (B.b μ (B.τ ν x) * v * (B.b μ (B.τ ν x))⁻¹) * (B.b ν x)⁻¹ =
      (B.b ν x * B.b μ (B.τ ν x)) * v * (B.b ν x * B.b μ (B.τ ν x))⁻¹ := fun v => by group
  simp only [T]
  rw [e, e', h, B.comm ν μ]
  set A := B.b ν x * B.b μ (B.τ ν x)
  calc B.s x μ ν * A * g (B.τ μ (B.τ ν x)) * (B.s x μ ν * A)⁻¹ = B.s x μ ν * (A * g (B.τ μ (B.τ ν x)) * A⁻¹) * (B.s x μ ν)⁻¹ := by group
    _ = A * g (B.τ μ (B.τ ν x)) * A⁻¹ := by rw [hc, mul_inv_cancel_right]

/-- The holonomy of a face in the variable `u`. -/
def face (u : Lk X) (x : X) (μ ν : Fin 4) : SUN 2 :=
  u x μ * B.T μ (fun y => u y ν) x * (B.T ν (fun y => u y μ) x)⁻¹ * (u x ν)⁻¹

/-- The field `U_μ = u_μ b_μ`. -/
def field (u : Lk X) : Lk X := fun x μ => u x μ * B.b μ x

theorem sign_face (u : Lk X) (x : X) (μ ν : Fin 4) : B.s x μ ν * plaq4 (fun μ => B.τ μ) (B.field u) x μ ν = B.face u x μ ν := by
  have h := B.flat x μ ν
  have hc := B.sign.central x μ ν
  have h2 : B.b ν (B.τ μ x) * (B.b μ (B.τ ν x))⁻¹ = (B.b μ x)⁻¹ * (B.s x μ ν * B.b ν x) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h]; group
  unfold plaq4 face field T
  simp only
  calc B.s x μ ν * (u x μ * B.b μ x * (u (B.τ μ x) ν * B.b ν (B.τ μ x)) * (u (B.τ ν x) μ * B.b μ (B.τ ν x))⁻¹ * (u x ν * B.b ν x)⁻¹)
      = B.s x μ ν * (u x μ * B.b μ x * u (B.τ μ x) ν * (B.b ν (B.τ μ x) * (B.b μ (B.τ ν x))⁻¹) * (u (B.τ ν x) μ)⁻¹ * (B.b ν x)⁻¹ * (u x ν)⁻¹) := by group
    _ = B.s x μ ν * (u x μ * B.b μ x * u (B.τ μ x) ν * (B.b μ x)⁻¹ * B.s x μ ν) * B.b ν x * (u (B.τ ν x) μ)⁻¹ * (B.b ν x)⁻¹ * (u x ν)⁻¹ := by rw [h2]; group
    _ = (B.s x μ ν * B.s x μ ν) * (u x μ * B.b μ x * u (B.τ μ x) ν * (B.b μ x)⁻¹) * B.b ν x * (u (B.τ ν x) μ)⁻¹ * (B.b ν x)⁻¹ * (u x ν)⁻¹ := by
        rw [← hc (u x μ * B.b μ x * u (B.τ μ x) ν * (B.b μ x)⁻¹), ← mul_assoc (B.s x μ ν)]
    _ = _ := by rw [B.sign.sq]; group

/-- The gauge transformation `g`, in the variable `u`. -/
def gact (g : X → SUN 2) (u : Lk X) : Lk X := fun x μ => g x * u x μ * (B.T μ g x)⁻¹

theorem gact_mul (g h : X → SUN 2) (u : Lk X) : B.gact g (B.gact h u) = B.gact (fun x => g x * h x) u := by
  funext x μ
  simp only [gact, T_mul]
  group

theorem gact_one (u : Lk X) : B.gact (fun _ => 1) u = u := by
  funext x μ; simp [gact, T_one]

theorem face_gact (g : X → SUN 2) (u : Lk X) (x : X) (μ ν : Fin 4) : B.face (B.gact g u) x μ ν = g x * B.face u x μ ν * (g x)⁻¹ := by
  have e : ∀ μ ν : Fin 4, B.T μ (fun y => B.gact g u y ν) = fun y => B.T μ g y * B.T μ (fun z => u z ν) y * (B.T μ (B.T ν g) y)⁻¹ := fun μ ν => by
    simp only [gact, T_mul, T_inv]
  unfold face
  rw [e μ ν, e ν μ, B.T_comm ν μ g]
  simp only [gact]
  group

variable [Fintype X]

/-- **The action in the variable `u`.** -/
def act (u : Lk X) : ℝ := ∑ x : X, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq 2 (B.face u x μ ν)

theorem act_eq_sigAct (u : Lk X) : sigAct (fun μ => B.τ μ) B.s (B.field u) = B.act u := by
  unfold sigAct act
  simp only [sign_face]

theorem act_nonneg (u : Lk X) : 0 ≤ B.act u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg 2 _

theorem continuous_T (μ : Fin 4) : Continuous fun g : X → SUN 2 => B.T μ g := by unfold T; fun_prop

theorem continuous_act : Continuous B.act := by
  unfold act face T
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
  exact (continuous_plaq 2).comp (by fun_prop)

theorem act_gact (g : X → SUN 2) (u : Lk X) : B.act (B.gact g u) = B.act u := by
  unfold act
  simp only [face_gact, plaq_conj]

theorem continuous_gact : Continuous fun p : (X → SUN 2) × Lk X => B.gact p.1 p.2 := by unfold gact T; fun_prop

theorem mp_mul_both (g h : SUN 2) : MeasurePreserving (fun v => g * v * h) (sunHaar 2) (sunHaar 2) :=
  (measurePreserving_mul_right (sunHaar 2) h).comp (measurePreserving_mul_left (sunHaar 2) g)

theorem mp_gact (g : X → SUN 2) : MeasurePreserving (B.gact g) (lkHaar X) (lkHaar X) :=
  measurePreserving_pi _ _ fun x => measurePreserving_pi _ _ fun μ => mp_mul_both (g x) (B.T μ g x)⁻¹

theorem mp_field : MeasurePreserving B.field (lkHaar X) (lkHaar X) :=
  measurePreserving_pi _ _ fun x => measurePreserving_pi _ _ fun μ => measurePreserving_mul_right (sunHaar 2) (B.b μ x)

theorem continuous_sigAct : Continuous (sigAct (fun μ => B.τ μ) B.s) := by
  unfold sigAct plaq4
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
  exact (continuous_plaq 2).comp (by fun_prop)

/-- **The twisted partition function in the variable `u`.** -/
theorem sigZ_eq (β : ℝ) : sigZ (fun μ => B.τ μ) B.s β = ∫ u, exp (-(β * B.act u)) ∂lkHaar X := by
  have hc : Continuous fun U : Lk X => exp (-(β * sigAct (fun μ => B.τ μ) B.s U)) := by have := B.continuous_sigAct; fun_prop
  have h := integral_map B.mp_field.measurable.aemeasurable (f := fun U : Lk X => exp (-(β * sigAct (fun μ => B.τ μ) B.s U)))
    (by rw [B.mp_field.map_eq]; exact hc.aestronglyMeasurable)
  rw [B.mp_field.map_eq] at h
  unfold sigZ
  rw [h]
  simp only [act_eq_sigAct]

/-! ## Central signs on the links -/

/-- Central signs on the links that do not change along the other directions. -/
structure Sgn (c : X → Fin 4 → SUN 2) : Prop where
  central : ∀ x μ g, c x μ * g = g * c x μ
  sq : ∀ x μ, c x μ * c x μ = 1
  shift : ∀ x μ ν, μ ≠ ν → c (B.τ ν x) μ = c x μ

/-- Multiply the links by the signs. -/
def flip (c : X → Fin 4 → SUN 2) (u : Lk X) : Lk X := fun x μ => c x μ * u x μ

variable {B} {c : X → Fin 4 → SUN 2}

theorem Sgn.T_eq (hc : B.Sgn c) (μ ν : Fin 4) (u : Lk X) (x : X) : B.T μ (fun y => flip c u y ν) x = c (B.τ μ x) ν * B.T μ (fun y => u y ν) x := by
  simp only [T, flip]
  rw [← mul_assoc (B.b μ x), ← hc.central]
  group

theorem act_flip (hc : B.Sgn c) (u : Lk X) : B.act (flip c u) = B.act u := by
  unfold act
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν hν => ?_
  have hμν : μ ≠ ν := (Finset.mem_filter.1 hν).2.ne
  congr 1
  unfold face
  rw [hc.T_eq, hc.T_eq, hc.shift x ν μ hμν.symm, hc.shift x μ ν hμν]
  exact central_plaq (hc.central x μ) (hc.central x ν) _ _ _ _

theorem gact_flip (hc : B.Sgn c) (g : X → SUN 2) (u : Lk X) : B.gact g (flip c u) = flip c (B.gact g u) := by
  funext x μ
  simp only [gact, flip]
  rw [← mul_assoc (g x), ← hc.central]
  group

theorem mp_flip (c : X → Fin 4 → SUN 2) : MeasurePreserving (flip c) (lkHaar X) (lkHaar X) :=
  measurePreserving_pi _ _ fun x => measurePreserving_pi _ _ fun μ => measurePreserving_mul_left (sunHaar 2) (c x μ)

theorem continuous_flip (c : X → Fin 4 → SUN 2) : Continuous (flip c) := by unfold flip; fun_prop

/-! ## The same over the quaternions -/

variable (B)

/-- The covariant shift of a field of quaternions. -/
def Tq (μ : Fin 4) (f : X → ℍ[ℝ]) : X → ℍ[ℝ] := fun x => qu (B.b μ x) * f (B.τ μ x) * star (qu (B.b μ x))

theorem Tq_qu (μ : Fin 4) (g : X → SUN 2) : B.Tq μ (fun x => qu (g x)) = fun x => qu (B.T μ g x) := by
  funext x; simp only [Tq, T, qu_mul, qu_inv]

/-- What a face opens by: `w_μ · T_μ w_ν − w_ν · T_ν w_μ`. -/
def opn (w : X → Fin 4 → ℍ[ℝ]) (x : X) (μ ν : Fin 4) : ℍ[ℝ] := w x μ * B.Tq μ (fun y => w y ν) x - w x ν * B.Tq ν (fun y => w y μ) x

/-- The unit quaternions of the links. -/
def quL (u : Lk X) : X → Fin 4 → ℍ[ℝ] := fun x μ => qu (u x μ)

theorem plaq_face (u : Lk X) (x : X) (μ ν : Fin 4) : plaq 2 (B.face u x μ ν) = 1 / 2 * ‖B.opn (quL u) x μ ν‖ ^ 2 := by
  have h1 : B.opn (quL u) x μ ν = (qu (B.face u x μ ν) - 1) * qu (u x ν * B.T ν (fun y => u y μ) x) := by
    unfold opn quL
    rw [B.Tq_qu μ fun y => u y ν, B.Tq_qu ν fun y => u y μ, sub_mul, one_mul, ← qu_mul, ← qu_mul, ← qu_mul]
    congr 2
    unfold face; group
  rw [plaq_eq_norm, h1, norm_mul, norm_qu, mul_one]

/-- **The action is a sum of squares.** -/
theorem act_eq_sq (u : Lk X) : B.act u = 1 / 2 * ∑ x : X, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ‖B.opn (quL u) x μ ν‖ ^ 2 := by
  unfold act
  simp only [plaq_face, Finset.mul_sum]

end Bg

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.Bg.sigZ_eq
#print axioms RH.TwistedTorus.Bg.act_eq_sq
