import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec25.HalphenFlow.UniverseLife
import Vendor.Whole.Dec24.GravityLaw.Friedmann.Equation

/-!
# One force, two laws, with matter in the universe

Tom, 2027-01-01: "chase it from one_force_two_laws with matter in it". `RH.HalphenFlow.one_force_two_laws` is about the empty closed universe: one force is the acceleration of its three sides in Einstein's equations and their velocity in the Ricci flow. Here the universe is filled with a fluid at rest, of any density `ρ(t)` and pressure `P(t)`, and it may have a cosmological constant `Λ`.

* **`einstein_fluid_iff`**: Einstein's equations `G + Λg = κT` for the closed universe with the fluid are `bᵢ'' = wallForce b i + push` and a constraint. `push = e^{2Σb} (κ(ρ − P)/2 + Λ)` is one number for all three sides.
* **`flow_fluid_iff`**: the flow `∂g = −2(Ric − S)` of space, with `S` the space part of `κ(T − ½ tr T g) + Λg` (`source_of_fluid`), is `bᵢ' = wallForce b i + push`.
* **`one_force_with_matter`**: so the one force is still one, matter and `Λ` included.
* **`stiff_same_force`**: for the stiffest fluid, `P = ρ`, and `Λ = 0` there is no push. The force is that of the empty universe, and the flow is the Ricci flow. Such matter enters the constraint only.
* **`uneven_with_matter`**: along the flow the unevenness of the sides never grows, whatever the fluid: the push is the same on all three, so it drops out of every difference.

**Triviality check.** Both laws are the Ricci tensor of space with the same source put beside it, so that they share a force is known once the source is written in the form `T − ½ tr T g`. The work is the Einstein tensor of the tree's metric with the fluid, all ten equations at every event. The flow is the one that has Einstein's space equations as its law; it is chosen for that, and it is not Hamilton's Ricci flow unless the push is zero.

**Not here.** How `ρ` and `P` depend on the size (`Rest.lean` takes `P = wρ`); fluids that move against the slices, and fields with a direction, like light with a magnetic field: those push the sides unequally.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open RH.GravityLaw RH.GravityLaw.BianchiNine RH.GravityLaw.Friedmann RH.HalphenFlow RH.VortexJoins
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp sin)
open scoped Matrix

/-! ## 1. Tensors that are diagonal in the three forms -/

/-- The tensor `Σ wₐ σᵃ σᵃ`. -/
def fr (w : Fin 4 → ℝ) (x : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := (coframe x)ᵀ * Matrix.diagonal w * coframe x

theorem fr_apply (w : Fin 4 → ℝ) (x : Coord 4) (k j : Fin 4) : fr w x k j = ∑ a, coframe x a k * coframe x a j * w a := by
  rw [fr, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

section frame
variable {x : Coord 4} (hs : sin (x 1) ≠ 0)
include hs

theorem frameVec_mul_coframe : frameVec x * coframe x = 1 := mul_eq_one_comm.1 (coframe_mul_frameVec hs)

/-- The weights are read off the tensor. -/
theorem fr_eq_zero_iff (u : Fin 4 → ℝ) : (∀ k j, fr u x k j = 0) ↔ ∀ a, u a = 0 := by
  constructor
  · intro h
    have h0 : fr u x = 0 := by ext k j; exact h k j
    have h1 : (frameVec x)ᵀ * fr u x * frameVec x = Matrix.diagonal u := by
      have e : (frameVec x)ᵀ * (coframe x)ᵀ = 1 := by rw [← Matrix.transpose_mul, coframe_mul_frameVec hs, Matrix.transpose_one]
      calc (frameVec x)ᵀ * fr u x * frameVec x = ((frameVec x)ᵀ * (coframe x)ᵀ) * Matrix.diagonal u * (coframe x * frameVec x) := by simp only [fr, Matrix.mul_assoc]
        _ = _ := by rw [e, coframe_mul_frameVec hs, Matrix.one_mul, Matrix.mul_one]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h1
    intro a
    have := congrFun (congrFun h1 a) a
    simpa using this.symm
  · intro h k j
    rw [fr_apply]; exact Finset.sum_eq_zero fun a _ => by rw [h a, mul_zero]

theorem inv_fr {w : Fin 4 → ℝ} (hw : ∀ a, w a ≠ 0) : (fr w x)⁻¹ = frameVec x * Matrix.diagonal (fun a => (w a)⁻¹) * (frameVec x)ᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  have e : Matrix.diagonal w * Matrix.diagonal (fun a => (w a)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext a; exact mul_inv_cancel₀ (hw a)
  calc fr w x * (frameVec x * Matrix.diagonal (fun a => (w a)⁻¹) * (frameVec x)ᵀ)
      = (coframe x)ᵀ * (Matrix.diagonal w * (coframe x * frameVec x) * Matrix.diagonal fun a => (w a)⁻¹) * (frameVec x)ᵀ := by simp only [fr, Matrix.mul_assoc]
    _ = (frameVec x * coframe x)ᵀ := by rw [coframe_mul_frameVec hs, Matrix.mul_one, e, Matrix.mul_one, Matrix.transpose_mul]
    _ = 1 := by rw [frameVec_mul_coframe hs, Matrix.transpose_one]

/-- The trace of one such tensor by the inverse of another. -/
theorem trace_fr {w : Fin 4 → ℝ} (hw : ∀ a, w a ≠ 0) (r : Fin 4 → ℝ) : ∑ k, ∑ j, (fr w x)⁻¹ k j * fr r x k j = ∑ a, r a / w a := by
  have e1 : ∑ k, ∑ j, (fr w x)⁻¹ k j * fr r x k j = ((fr w x)⁻¹ * (fr r x)ᵀ).trace := by simp [Matrix.trace, Matrix.mul_apply]
  have e2 : (fr r x)ᵀ = fr r x := by simp only [fr, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have e3 : (frameVec x)ᵀ * (coframe x)ᵀ = 1 := by rw [← Matrix.transpose_mul, coframe_mul_frameVec hs, Matrix.transpose_one]
  have e4 : (fr w x)⁻¹ * fr r x = frameVec x * (Matrix.diagonal (fun a => (w a)⁻¹) * Matrix.diagonal r * coframe x) := by
    rw [inv_fr hs hw]
    calc _ = frameVec x * (Matrix.diagonal (fun a => (w a)⁻¹) * ((frameVec x)ᵀ * (coframe x)ᵀ) * Matrix.diagonal r * coframe x) := by simp only [fr, Matrix.mul_assoc]
      _ = _ := by rw [e3, Matrix.mul_one]
  rw [e1, e2, e4, Matrix.trace_mul_comm, Matrix.mul_assoc, coframe_mul_frameVec hs, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun a _ => by rw [div_eq_inv_mul]

/-- Einstein's equations at one event, on the weights. -/
theorem einstein_weights {g : MetricField 4} {T : Matrix (Fin 4) (Fin 4) ℝ} {w r τ : Fin 4 → ℝ} (hw : ∀ a, w a ≠ 0) (hg : g x = fr w x) (hr : ∀ k j, ricci g k j x = fr r x k j) (hT : ∀ k j, T k j = fr τ x k j) (Λ κ : ℝ) :
    (∀ k j, einsteinTensor g k j x + Λ * g x k j = κ * T k j) ↔ ∀ a, r a - 1 / 2 * (∑ c, r c / w c) * w a + Λ * w a = κ * τ a := by
  have hS : scalarCurvature g x = ∑ c, r c / w c := by
    rw [scalarCurvature, ← trace_fr hs hw r]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [inverseMetric, hg, hr]
  have e : ∀ k j, einsteinTensor g k j x + Λ * g x k j - κ * T k j = fr (fun a => r a - 1 / 2 * (∑ c, r c / w c) * w a + Λ * w a - κ * τ a) x k j := fun k j => by
    rw [einsteinTensor, hS, hg, hr, hT]
    simp only [fr_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h := fr_eq_zero_iff hs fun a => r a - 1 / 2 * (∑ c, r c / w c) * w a + Λ * w a - κ * τ a
  simp only [← e, sub_eq_zero] at h
  exact h

end frame

/-! ## 2. The fluid -/

/-- The covector of a fluid at rest on the slices, `−N dt`. -/
def atRest (N : ℝ → ℝ) (p : Coord 4) : Coord 4 := fun i => if i = 0 then -N (p 0) else 0

/-- The stress of a fluid at rest in the closed universe, `RH.GravityLaw.Friedmann.perfectFluid` on the tree's metric. -/
def fluid (b : Fin 3 → ℝ → ℝ) (ρ P : ℝ → ℝ) : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  perfectFluid (mixmasterMetric b) (fun p => ρ (p 0)) (fun p => P (p 0)) (atRest fun t => exp (∑ i, b i t))

/-- What matter and `Λ` add to the force, the same on every side. -/
def push (κ Λ ρ P : ℝ) (b : Fin 3 → ℝ) : ℝ := exp (2 * ∑ k, b k) * (κ * (ρ - P) / 2 + Λ)

/-- The weights of the metric. -/
def gw (b : Fin 3 → ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ := ![-exp (2 * ∑ k, b k t), exp (2 * b 0 t), exp (2 * b 1 t), exp (2 * b 2 t)]

/-- The weights of the stress. -/
def tw (b : Fin 3 → ℝ → ℝ) (ρ P : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ := ![ρ t * exp (2 * ∑ k, b k t), P t * exp (2 * b 0 t), P t * exp (2 * b 1 t), P t * exp (2 * b 2 t)]

theorem exp_sq_sum (c : Fin 3 → ℝ) : exp (∑ k, c k) ^ 2 = exp (2 * ∑ k, c k) := by rw [← Real.exp_nat_mul]; norm_num

theorem gw_ne (b : Fin 3 → ℝ → ℝ) (t : ℝ) (a : Fin 4) : gw b t a ≠ 0 := by
  fin_cases a <;> simp [gw, Real.exp_ne_zero]

theorem metric_fr (b : Fin 3 → ℝ → ℝ) (x : Coord 4) : mixmasterMetric b x = fr (gw b (x 0)) x := by
  ext k j
  rw [fr_apply]
  simp only [mixmasterMetric, bianchiNine, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  have e := exp_sq_sum fun k => b k (x 0)
  simp [frameMetric, gw, e]
  ring

theorem fluid_fr (b : Fin 3 → ℝ → ℝ) (ρ P : ℝ → ℝ) (x : Coord 4) (k j : Fin 4) : fluid b ρ P x k j = fr (tw b ρ P (x 0)) x k j := by
  have e := exp_sq_sum fun k => b k (x 0)
  have h0 : ∀ i, atRest (fun t => exp (∑ i, b i t)) x i = -exp (∑ i, b i (x 0)) * coframe x 0 i := fun i => by fin_cases i <;> simp [atRest, coframe]
  rw [fluid, perfectFluid, Matrix.of_apply, h0, h0, metric_fr, fr_apply, fr_apply]
  simp only [Fin.sum_univ_four, gw, tw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (ρ (x 0) + P (x 0)) * (coframe x 0 k * coframe x 0 j) * e

/-- The trace of the stress is `3P − ρ`. -/
theorem fluid_trace (b : Fin 3 → ℝ → ℝ) (ρ P : ℝ → ℝ) {x : Coord 4} (hs : sin (x 1) ≠ 0) : ∑ k, ∑ j, inverseMetric (mixmasterMetric b) x k j * fluid b ρ P x k j = 3 * P (x 0) - ρ (x 0) := by
  simp only [inverseMetric, metric_fr, fluid_fr]
  rw [trace_fr hs (gw_ne b _)]
  simp only [Fin.sum_univ_four, gw, tw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h := Real.exp_ne_zero (2 * ∑ k, b k (x 0))
  have h0 := Real.exp_ne_zero (2 * b 0 (x 0))
  have h1 := Real.exp_ne_zero (2 * b 1 (x 0))
  have h2 := Real.exp_ne_zero (2 * b 2 (x 0))
  field_simp; ring

/-! ## 3. Einstein's equations -/

theorem all_three {p : Fin 3 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩

theorem solve {r y₀ y₁ y₂ d f K L M : ℝ} (hr : r = -d - (y₀ + y₁ + y₂) - f) :
    (r + 1 / 2 * (-r + (y₀ + y₁ + y₂)) - L = M ∧ y₀ - 1 / 2 * (-r + (y₀ + y₁ + y₂)) + L = K ∧ y₁ - 1 / 2 * (-r + (y₀ + y₁ + y₂)) + L = K ∧ y₂ - 1 / 2 * (-r + (y₀ + y₁ + y₂)) + L = K) ↔
      (d + f + 2 * (M + L) = 0 ∧ y₀ = (M - K) / 2 + L ∧ y₁ = (M - K) / 2 + L ∧ y₂ = (M - K) / 2 + L) := by
  constructor <;> rintro ⟨h, h0, h1, h2⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem sum_force (b : Fin 3 → ℝ) : wallForce b 0 + wallForce b 1 + wallForce b 2 = wallPot b := by
  rw [wallForce_zero, wallForce_one, wallForce_two, wallPot_eq]; ring

/-- **Einstein's equations of the closed universe with a fluid and `Λ`**: one push is added to the acceleration of every side. -/
theorem einstein_fluid_iff {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) (κ Λ : ℝ) (ρ P : ℝ → ℝ) :
    EinsteinEquation (mixmasterMetric b) Λ κ (fluid b ρ P) (eulerSlab I) ↔ ∀ t ∈ I,
      dewitt (fun i => deriv (b i) t) + wallPot (fun k => b k t) + 2 * exp (2 * ∑ k, b k t) * (κ * ρ t + Λ) = 0 ∧
        ∀ i, deriv (deriv (b i)) t = wallForce (fun k => b k t) i + push κ Λ (ρ t) (P t) fun k => b k t := by
  rw [← forall_eulerSlab]
  refine forall₂_congr fun x hx => ?_
  have hn := hI.mem_nhds hx.1
  have hc : ∀ i, ContDiffAt ℝ 2 (b i) (x 0) := fun i => (hb i).contDiffAt hn
  have hNc : ContDiffAt ℝ 2 (fun t => exp (∑ i, b i t)) (x 0) := (ContDiffAt.sum fun i _ => hc i).exp
  have hr : ∀ k j, ricci (mixmasterMetric b) k j x = fr (ricFrame (fun t => exp (∑ i, b i t)) b (x 0)) x k j := fun k j => by
    rw [fr_apply, mixmasterMetric, ricci_bianchiNine hNc (Real.exp_ne_zero _) hx.2 hc]
  rw [einstein_weights hx.2 (gw_ne b (x 0)) (metric_fr b x) hr (fluid_fr b ρ P x)]
  have hd : deriv (fun t => exp (∑ i, b i t)) (x 0) / exp (∑ i, b i (x 0)) = ∑ i, deriv (b i) (x 0) := by
    have h2 : HasDerivAt (fun t => ∑ i, b i t) (∑ i, deriv (b i) (x 0)) (x 0) := HasDerivAt.fun_sum fun i _ => ((hc i).differentiableAt (by norm_num)).hasDerivAt
    rw [h2.exp.deriv]; field_simp
  have hZ := Real.exp_ne_zero (2 * ∑ k, b k (x 0))
  have he : ∀ i, exp (2 * b i (x 0)) ≠ 0 := fun i => Real.exp_ne_zero _
  have e2 := exp_sq_sum fun k => b k (x 0)
  have rs : ∀ i, ricSpace (fun t => exp (∑ i, b i t)) b (x 0) i = exp (2 * b i (x 0)) / exp (2 * ∑ k, b k (x 0)) * (deriv (deriv (b i)) (x 0) - wallForce (fun k => b k (x 0)) i) := fun i => by
    rw [ricSpace, hd, e2, div_self hZ, sub_self, mul_zero, add_zero, one_mul]
  have r0 : ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 0 = -dewitt (fun i => deriv (b i) (x 0)) - ∑ i, deriv (deriv (b i)) (x 0) := by
    show ∑ i, (deriv (fun t => exp (∑ i, b i t)) (x 0) / exp (∑ i, b i (x 0)) * deriv (b i) (x 0) - deriv (b i) (x 0) ^ 2 - deriv (deriv (b i)) (x 0)) = _
    rw [hd, dewitt_eq]; simp only [Fin.sum_univ_three]; ring
  have r1 : ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 1 = ricSpace (fun t => exp (∑ i, b i t)) b (x 0) 0 := rfl
  have r2 : ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 2 = ricSpace (fun t => exp (∑ i, b i t)) b (x 0) 1 := rfl
  have r3 : ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 3 = ricSpace (fun t => exp (∑ i, b i t)) b (x 0) 2 := rfl
  rw [Fin.forall_fin_succ, all_three, all_three]
  simp only [show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl, Fin.sum_univ_four, r1, r2, r3, rs, gw, tw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have key := solve (r := ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 0) (y₀ := deriv (deriv (b 0)) (x 0) - wallForce (fun k => b k (x 0)) 0) (y₁ := deriv (deriv (b 1)) (x 0) - wallForce (fun k => b k (x 0)) 1)
    (y₂ := deriv (deriv (b 2)) (x 0) - wallForce (fun k => b k (x 0)) 2) (d := dewitt fun i => deriv (b i) (x 0)) (f := wallPot fun k => b k (x 0))
    (K := κ * P (x 0) * exp (2 * ∑ k, b k (x 0))) (L := Λ * exp (2 * ∑ k, b k (x 0))) (M := κ * ρ (x 0) * exp (2 * ∑ k, b k (x 0))) (by rw [r0, ← sum_force]; simp only [Fin.sum_univ_three]; ring)
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  simp only [push]
  generalize ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 0 = r at *
  generalize exp (2 * ∑ k, b k (x 0)) = Z at *
  generalize exp (2 * b 0 (x 0)) = X at *
  generalize exp (2 * b 1 (x 0)) = Y at *
  generalize exp (2 * b 2 (x 0)) = W at *
  have tr : ∀ u v w : ℝ, r / -Z + X / Z * u / X + Y / Z * v / Y + W / Z * w / W = (-r + (u + v + w)) / Z := fun u v w => by field_simp; ring
  simp only [tr]
  have side : ∀ {V : ℝ}, V ≠ 0 → ∀ y s, (V / Z * y - 1 / 2 * (s / Z) * V + Λ * V = κ * (P (x 0) * V) ↔ y - 1 / 2 * s + Λ * Z = κ * P (x 0) * Z) := fun {V} hV y s => by
    constructor <;> intro h
    · field_simp at h; linear_combination h / 2
    · field_simp; linear_combination 2 * h
  have top : ∀ s, (r - 1 / 2 * (s / Z) * -Z + Λ * -Z = κ * (ρ (x 0) * Z) ↔ r + 1 / 2 * s - Λ * Z = κ * ρ (x 0) * Z) := fun s => by
    have e : 1 / 2 * (s / Z) * -Z = -(1 / 2 * s) := by field_simp
    rw [e]; constructor <;> intro h <;> linarith
  rw [side h0, side h1, side h2, top, key]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;> constructor <;> intro h <;> linear_combination h

/-! ## 4. The flow with the same source -/

/-- The space part of `κ(T − ½ tr T g) + Λg` for the fluid is `(κ(ρ − P)/2 + Λ)` times the metric. -/
theorem source_of_fluid (b : Fin 3 → ℝ → ℝ) (ρ P : ℝ → ℝ) (κ Λ : ℝ) {x : Coord 4} (hs : sin (x 1) ≠ 0) (k j : Fin 3) :
    κ * (fluid b ρ P x k.succ j.succ - 1 / 2 * (∑ k, ∑ j, inverseMetric (mixmasterMetric b) x k j * fluid b ρ P x k j) * mixmasterMetric b x k.succ j.succ) + Λ * mixmasterMetric b x k.succ j.succ =
      (κ * (ρ (x 0) - P (x 0)) / 2 + Λ) * mixmasterMetric b x k.succ j.succ := by
  rw [fluid_trace b ρ P hs, fluid, perfectFluid, Matrix.of_apply]
  simp only [atRest, Fin.succ_ne_zero, if_false]
  ring

/-- A change of the universe at rest, read on its sides. -/
theorem still_deriv_iff {c : ℝ → Fin 3 → ℝ} {s : ℝ} {r : Fin 3 → ℝ} :
    (∀ x : Coord 4, sin (x 1) ≠ 0 → ∀ k j, HasDerivAt (fun s => still (c s) x k j) (∑ i : Fin 3, coframe x i.succ k * coframe x i.succ j * (exp (2 * c s i) * (2 * r i))) s) ↔ ∀ i, HasDerivAt (fun s => c s i) (r i) s := by
  constructor
  · intro h i
    have h1 := h eastPt (by simp [eastPt]) i.succ i.succ
    simp only [still_apply, coframe_eastPt, coframe_eastPt_zero] at h1
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_zero, zero_add] at h1
    have h2 := (h1.log (Real.exp_ne_zero _)).div_const 2
    simp only [Real.log_exp] at h2
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only; ring
    · have := Real.exp_ne_zero (2 * c s i); field_simp
  · intro h x _ k j
    simp only [still_apply]
    exact (HasDerivAt.fun_sum fun i _ => (((h i).const_mul 2).exp).const_mul (coframe x i.succ k * coframe x i.succ j)).const_add _

/-- **The flow of space with the same matter**: `∂g = −2v (Ric − S)` at the speed `v = e^{2Σb}` is `bᵢ' = wallForce b i + push`. `S` is the source of `source_of_fluid`, on space. -/
theorem flow_fluid_iff {c : ℝ → Fin 3 → ℝ} {s κ Λ ρ P : ℝ} :
    (∀ x : Coord 4, sin (x 1) ≠ 0 → ∀ k j, HasDerivAt (fun s => still (c s) x k j)
      (-2 * (exp (2 * ∑ k, c s k) * (ricci (still (c s)) k j x - (κ * (ρ - P) / 2 + Λ) * (still (c s) x k j + coframe x 0 k * coframe x 0 j)))) s) ↔
      ∀ i, HasDerivAt (fun s => c s i) (wallForce (c s) i + push κ Λ ρ P (c s)) s := by
  rw [← still_deriv_iff]
  refine forall₂_congr fun x hx => forall₂_congr fun k j => ?_
  have e : -2 * (exp (2 * ∑ k, c s k) * (ricci (still (c s)) k j x - (κ * (ρ - P) / 2 + Λ) * (still (c s) x k j + coframe x 0 k * coframe x 0 j))) =
      ∑ i : Fin 3, coframe x i.succ k * coframe x i.succ j * (exp (2 * c s i) * (2 * (wallForce (c s) i + push κ Λ ρ P (c s)))) := by
    have hZ := Real.exp_ne_zero (2 * ∑ k, c s k)
    have a : ∀ u v : ℝ, -u + v + u = v := fun u v => by ring
    have q : ∀ i, exp (2 * ∑ k, c s k) * ricSide (c s) i = -wallForce (c s) i := fun i => by rw [ricSide]; field_simp
    rw [ricci_still hx, still_apply, a]
    simp only [push]
    have q0 := q 0
    have q1 := q 1
    have q2 := q 2
    clear q
    generalize exp (2 * ∑ k, c s k) = Z at *
    simp only [Fin.sum_univ_three]
    linear_combination (-2 * (coframe x (Fin.succ 0) k * coframe x (Fin.succ 0) j * exp (2 * c s 0))) * q0 + (-2 * (coframe x (Fin.succ 1) k * coframe x (Fin.succ 1) j * exp (2 * c s 1))) * q1 + (-2 * (coframe x (Fin.succ 2) k * coframe x (Fin.succ 2) j * exp (2 * c s 2))) * q2
  rw [e]

/-- **One force, two laws, with matter.** The same `wallForce b i + push` is the acceleration of the sides in Einstein's equations with the fluid and `Λ`, and their velocity in the flow of space with the same source. -/
theorem one_force_with_matter {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) (κ Λ : ℝ) (ρ P : ℝ → ℝ) :
    (EinsteinEquation (mixmasterMetric b) Λ κ (fluid b ρ P) (eulerSlab I) → ∀ t ∈ I, ∀ i, deriv (deriv (b i)) t = wallForce (fun k => b k t) i + push κ Λ (ρ t) (P t) fun k => b k t) ∧
      ((∀ t ∈ I, ∀ x : Coord 4, sin (x 1) ≠ 0 → ∀ k j, HasDerivAt (fun s => still (fun i => b i s) x k j)
        (-2 * (exp (2 * ∑ k, b k t) * (ricci (still fun i => b i t) k j x - (κ * (ρ t - P t) / 2 + Λ) * (still (fun i => b i t) x k j + coframe x 0 k * coframe x 0 j)))) t) ↔
          ∀ t ∈ I, ∀ i, HasDerivAt (b i) (wallForce (fun k => b k t) i + push κ Λ (ρ t) (P t) fun k => b k t) t) :=
  ⟨fun h t ht i => ((einstein_fluid_iff hI hb κ Λ ρ P).1 h t ht).2 i, forall₂_congr fun _ _ => flow_fluid_iff (c := fun s i => b i s)⟩

/-! ## 5. What the push does not do -/

/-- **The stiffest matter does not push**: with `P = ρ` and no `Λ` the force is that of the empty universe. -/
theorem stiff_no_push (κ ρ : ℝ) (b : Fin 3 → ℝ) : push κ 0 ρ ρ b = 0 := by simp [push]

/-- So with stiff matter Einstein's equations have the empty universe's accelerations, and matter is in the constraint only. -/
theorem stiff_same_force {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) (κ : ℝ) (ρ : ℝ → ℝ) :
    EinsteinEquation (mixmasterMetric b) 0 κ (fluid b ρ ρ) (eulerSlab I) ↔ ∀ t ∈ I, dewitt (fun i => deriv (b i) t) + wallPot (fun k => b k t) = -(2 * κ * ρ t * exp (2 * ∑ k, b k t)) ∧
      ∀ i, deriv (deriv (b i)) t = wallForce (fun k => b k t) i := by
  rw [einstein_fluid_iff hI hb]
  simp only [stiff_no_push, add_zero]
  refine forall₂_congr fun t _ => and_congr_left fun _ => ?_
  constructor <;> intro h <;> linarith

/-- **The unevenness of the sides never grows along the flow, whatever matter there is.** -/
theorem uneven_with_matter {c : ℝ → Fin 3 → ℝ} {p : ℝ → ℝ} {L : ℝ} (h : ∀ s ∈ Set.Icc 0 L, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c s) i + p s) s) : AntitoneOn (fun s => aniso (c s)) (Set.Icc 0 L) := by
  have hd : ∀ s ∈ Set.Icc 0 L, HasDerivAt (fun s => aniso (c s)) (anisoRate (c s)) s := fun s hs => by
    have h' := h s hs
    refine (((((h' 0).fun_sub (h' 1)).fun_pow 2).fun_add (((h' 1).fun_sub (h' 2)).fun_pow 2)).fun_add (((h' 2).fun_sub (h' 0)).fun_pow 2)).congr_deriv ?_
    unfold anisoRate; push_cast; ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hd s (interior_subset hs)).deriv]
  exact (anisoRate_le _).1

end RH.MatterFlow

end

#print axioms RH.MatterFlow.einstein_fluid_iff
#print axioms RH.MatterFlow.flow_fluid_iff
#print axioms RH.MatterFlow.one_force_with_matter
#print axioms RH.MatterFlow.stiff_same_force
#print axioms RH.MatterFlow.uneven_with_matter
