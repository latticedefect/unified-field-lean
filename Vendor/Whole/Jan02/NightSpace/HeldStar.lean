import Vendor.Whole.Jan01.MatterFalls.Star
import Vendor.Whole.Dec24.GravityLaw.Identities.Bianchi

/-!
# What holds a star up is that its matter is kept

**In plain words.** A star stands still when the slope of its pressure carries its weight. The tree has that balance from Einstein's equation (`RH.MatterFalls.balance`). Here it is found without Einstein's equation: it is the statement that energy and momentum are kept, in the star's own metric, whatever made that metric. Matter that presses outward and sideways by different amounts has one more term: the difference, twice, over the distance.

* **`pressed_div`**: in a diagonal metric, in any dimension, a stress with the pressure `τᵢ` in the direction `i` has the divergence `∂ⱼτⱼ + Σᵢ (τⱼ − τᵢ) ∂ⱼfᵢ`. Only differences of pressures are pushed by the metric.
* **`held_div`**: for a round body at rest with the pressure `P` outward and `S` sideways it is `P′ + (ρ + P) ν′ + 2(P − S)/r` outward and zero in the other three directions.
* **`held_iff`**, **`fluid_iff`**: kept exactly when that is zero. **`three_kept`**: under the three equations of a star it is.
* **`dust_cannot_rest`**: without pressure it stays at rest only where nothing pulls. **`side_holds`**: pressure sideways alone holds it up when `2S/r = ρ ν′`.

**What it teaches.** The balance is not a law of gravity. Gravity says what `ν` is; that the matter is kept says what the pressure must do. `three_kept` asks two derivatives of the metric, where `source_conserved` asks three.

**What it is not.** It does not say that such a star exists or is stable. The result is classical (Tolman, Oppenheimer and Volkoff 1939; Lemaître 1933 for the sideways pressure).

**Triviality check.** `pressed_div` is the work; the rest reads it at `τ = (−ρ, P, S, S)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.HeldStar

open scoped BigOperators Topology Matrix
open Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Covariance RH.GravityLaw.Identities RH.GravityLaw.Friedmann RH.MatterFalls

section Diagonal

variable {n : ℕ} {e : Fin n → ℝ} {f τ : Fin n → Coord n → ℝ} {p : Coord n}

/-- The stress with the pressure `τᵢ` in the direction `i`, both indices down. -/
def pressed (e : Fin n → ℝ) (f τ : Fin n → Coord n → ℝ) : MetricField n := fun q => Matrix.diagonal fun i => e i * Real.exp (2 * f i q) * τ i q

theorem pressed_apply (q : Coord n) (i j : Fin n) : pressed e f τ q i j = if i = j then e i * Real.exp (2 * f i q) * τ i q else 0 := by
  simp [pressed, Matrix.diagonal_apply]

theorem part_pressed (hf : ∀ i, DifferentiableAt ℝ (f i) p) (hτ : ∀ i, DifferentiableAt ℝ (τ i) p) (a i j : Fin n) :
    coordPartial a (fun q => pressed e f τ q i j) p = if i = j then e i * Real.exp (2 * f i p) * (2 * coordPartial a (f i) p * τ i p + coordPartial a (τ i) p) else 0 := by
  by_cases h : i = j
  · simp only [pressed_apply, if_pos h]
    have d : DifferentiableAt ℝ (fun q => Real.exp (2 * f i q)) p := ((hf i).const_mul 2).exp
    rw [coordPartial_mul (d.const_mul (e i)) (hτ i), coordPartial_const_mul, coordPartial_exp ((hf i).const_mul 2), coordPartial_const_mul]
    ring
  · simp [pressed_apply, h]

/-- **The divergence of a stress along the axes**, in a diagonal metric. -/
theorem pressed_div (he : ∀ i, e i = 1 ∨ e i = -1) (hf : ∀ i, DifferentiableAt ℝ (f i) p) (hτ : ∀ i, DifferentiableAt ℝ (τ i) p) (j : Fin n) :
    covDiv (diagExp e f) (pressed e f τ) j p = coordPartial j (τ j) p + ∑ i, (τ j p - τ i p) * coordPartial j (f i) p := by
  have one : ∀ i, e i * Real.exp (-(2 * f i p)) * (e i * Real.exp (2 * f i p)) = 1 := fun i => by
    calc _ = (e i * e i) * (Real.exp (-(2 * f i p)) * Real.exp (2 * f i p)) := by ring
      _ = 1 := by rw [sign_mul_self he, ← Real.exp_add]; simp
  have two : ∀ i, e i * Real.exp (-(2 * f i p)) * (ratio e f j i p * (e j * Real.exp (2 * f j p))) = 1 := fun i => by
    have r : ratio e f j i p = e j * Real.exp (-(2 * f j p)) * (e i * Real.exp (2 * f i p)) := by
      rw [ratio, sub_eq_add_neg, Real.exp_add]; ring
    rw [r]; linear_combination (e i * Real.exp (-(2 * f i p)) * (e i * Real.exp (2 * f i p))) * one j + one i
  have row : ∀ i, ∑ k, inverseMetric (diagExp e f) p i k * covDeriv (diagExp e f) (pressed e f τ) i k j p = (if i = j then coordPartial j (τ j) p else 0) + (τ j p - τ i p) * coordPartial j (f i) p := fun i => by
    simp only [inverseMetric_diagExp he, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [covDeriv, part_pressed hf hτ]
    simp only [christoffel_diagExp he hf, pressed_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : i = j
    · subst h
      simp only [diagGamma, if_true, ratio_self he]
      linear_combination coordPartial i (τ i) p * one i
    · have h' : ¬ j = i := fun k => h k.symm
      simp only [diagGamma, if_true, if_neg h, if_neg h']
      linear_combination (coordPartial j (f i) p * τ j p) * two i - (coordPartial j (f i) p * τ i p) * one i
  rw [covDiv, Finset.sum_congr rfl fun i _ => row i, Finset.sum_add_distrib]
  simp

end Diagonal

variable {ν lam ρ P S : ℝ → ℝ} {p : Coord 4} {J : Set ℝ} {Λ κ : ℝ}

/-- **A body at rest that presses `P` outward and `S` sideways.** -/
def held (ν lam ρ P S : ℝ → ℝ) : MetricField 4 := pressed sgn (fun i q => outw ν lam i (q 1) + side i (q 2)) fun i q => (![fun r => -ρ r, P, S, S] : Fin 4 → ℝ → ℝ) i (q 1)

/-- With one pressure it is the fluid at rest. -/
theorem held_eq_rest (ν lam ρ P : ℝ → ℝ) : held ν lam ρ P P = rest ν lam ρ P := by
  funext q
  ext k j
  have sq : Real.exp (ν (q 1)) * Real.exp (ν (q 1)) = Real.exp (2 * ν (q 1)) := by rw [← Real.exp_add]; congr 1; ring
  rw [held, pressed_apply, rest, perfectFluid, Matrix.of_apply, RH.MatterFalls.star, diagExp_apply]
  by_cases h : k = j
  · subst h
    fin_cases k
    · simp [sgn, outw, side, still]; linear_combination -(ρ (q 1) + P (q 1)) * sq
    · simp [sgn, outw, side, still]; ring
    · simp [sgn, outw, side, still]; ring
    · simp [sgn, outw, side, still]; ring
  · by_cases hk : k = 0
    · have : j ≠ 0 := fun e => h (hk.trans e.symm)
      simp [h, still, this]
    · simp [h, still, hk]

/-- **The divergence of a round body at rest.** -/
theorem held_div (hν : DifferentiableAt ℝ ν (p 1)) (hl : DifferentiableAt ℝ lam (p 1)) (hρ : DifferentiableAt ℝ ρ (p 1)) (hP : DifferentiableAt ℝ P (p 1)) (hS : DifferentiableAt ℝ S (p 1))
    (hr : 0 < p 1) (hs : Real.sin (p 2) ≠ 0) (j : Fin 4) :
    covDiv (star ν lam) (held ν lam ρ P S) j p = if j = 1 then deriv P (p 1) + (ρ (p 1) + P (p 1)) * deriv ν (p 1) + 2 * (P (p 1) - S (p 1)) / p 1 else 0 := by
  have ho : ∀ i, DifferentiableAt ℝ (outw ν lam i) (p 1) := fun i => by
    fin_cases i
    · exact hν
    · exact hl
    · exact Real.differentiableAt_log hr.ne'
    · exact Real.differentiableAt_log hr.ne'
  have hd : ∀ i, DifferentiableAt ℝ (side i) (p 2) := fun i => (side_smooth hs i).differentiableAt (by norm_num)
  have hf : ∀ i, DifferentiableAt ℝ (fun q : Coord 4 => outw ν lam i (q 1) + side i (q 2)) p := fun i =>
    (DifferentiableAt.comp (g := outw ν lam i) (f := fun q : Coord 4 => q 1) p (ho i) (differentiableAt_apply 1 p)).add (DifferentiableAt.comp (g := side i) (f := fun q : Coord 4 => q 2) p (hd i) (differentiableAt_apply 2 p))
  have ht : ∀ i, DifferentiableAt ℝ ((![fun r => -ρ r, P, S, S] : Fin 4 → ℝ → ℝ) i) (p 1) := fun i => by
    fin_cases i
    · exact hρ.neg
    · exact hP
    · exact hS
    · exact hS
  have hτ : ∀ i, DifferentiableAt ℝ (fun q : Coord 4 => (![fun r => -ρ r, P, S, S] : Fin 4 → ℝ → ℝ) i (q 1)) p := fun i =>
    DifferentiableAt.comp (g := (![fun r => -ρ r, P, S, S] : Fin 4 → ℝ → ℝ) i) (f := fun q : Coord 4 => q 1) p (ht i) (differentiableAt_apply 1 p)
  have z : deriv (fun _ : ℝ => (0 : ℝ)) (p 2) = 0 := deriv_const _ _
  have g : ∀ i, coordPartial j (fun q : Coord 4 => outw ν lam i (q 1) + side i (q 2)) p = (if j = 1 then deriv (outw ν lam i) (p 1) else 0) + if j = 2 then deriv (side i) (p 2) else 0 := fun i => part_sum (ho i) (hd i) j
  rw [RH.MatterFalls.star, held, pressed_div sgn_or hf hτ]
  simp only [g, coordPartial_coord_fun, Fin.sum_univ_four]
  have o2 : deriv (outw ν lam 2) (p 1) = 1 / p 1 := log_one
  have o3 : deriv (outw ν lam 3) (p 1) = 1 / p 1 := log_one
  have o0 : deriv (outw ν lam 0) (p 1) = deriv ν (p 1) := rfl
  have s0 : deriv (side 0) (p 2) = 0 := z
  have s1 : deriv (side 1) (p 2) = 0 := z
  have s2 : deriv (side 2) (p 2) = 0 := z
  rw [o0, o2, o3, s0, s1, s2]
  fin_cases j
  · simp
  · simp; ring
  · simp
  · simp

/-- **The matter is kept exactly when the pressures carry the weight.** -/
theorem held_iff (hν : DifferentiableAt ℝ ν (p 1)) (hl : DifferentiableAt ℝ lam (p 1)) (hρ : DifferentiableAt ℝ ρ (p 1)) (hP : DifferentiableAt ℝ P (p 1)) (hS : DifferentiableAt ℝ S (p 1))
    (hr : 0 < p 1) (hs : Real.sin (p 2) ≠ 0) :
    (∀ j, covDiv (star ν lam) (held ν lam ρ P S) j p = 0) ↔ deriv P (p 1) = -(ρ (p 1) + P (p 1)) * deriv ν (p 1) - 2 * (P (p 1) - S (p 1)) / p 1 := by
  simp only [held_div hν hl hρ hP hS hr hs]
  constructor
  · intro h
    have := h 1
    rw [if_pos rfl] at this
    linear_combination this
  · intro h j
    split_ifs
    · rw [h]; ring
    · rfl

/-- **For a fluid: the balance of Tolman, Oppenheimer and Volkoff, without Einstein's equation.** -/
theorem fluid_iff (hν : DifferentiableAt ℝ ν (p 1)) (hl : DifferentiableAt ℝ lam (p 1)) (hρ : DifferentiableAt ℝ ρ (p 1)) (hP : DifferentiableAt ℝ P (p 1)) (hr : 0 < p 1) (hs : Real.sin (p 2) ≠ 0) :
    (∀ j, covDiv (star ν lam) (rest ν lam ρ P) j p = 0) ↔ deriv P (p 1) = -(ρ (p 1) + P (p 1)) * deriv ν (p 1) := by
  rw [← held_eq_rest, held_iff hν hl hρ hP hP hr hs, sub_self, mul_zero, zero_div, sub_zero]

/-- **Under the three equations of a star its matter is kept.** -/
theorem three_kept (hJ : IsOpen J) (hp : ∀ r ∈ J, 0 < r) (hν : ∀ r ∈ J, ContDiffAt ℝ 2 ν r) (hl : ∀ r ∈ J, ContDiffAt ℝ 2 lam r) (hκ : κ ≠ 0) (h : ∀ r ∈ J, Three Λ κ ν lam ρ P r)
    (hr : p 1 ∈ J) (hρ : DifferentiableAt ℝ ρ (p 1)) (hs : Real.sin (p 2) ≠ 0) (j : Fin 4) : covDiv (star ν lam) (rest ν lam ρ P) j p = 0 := by
  have b := balance hJ hp hν hl hκ h hr
  exact (fluid_iff ((hν _ hr).differentiableAt (by norm_num)) ((hl _ hr).differentiableAt (by norm_num)) hρ b.differentiableAt (hp _ hr) hs).2 b.deriv j

/-- **Dust cannot stay at rest where it is pulled.** -/
theorem dust_cannot_rest (hν : DifferentiableAt ℝ ν (p 1)) (hl : DifferentiableAt ℝ lam (p 1)) (hρ : DifferentiableAt ℝ ρ (p 1)) (hr : 0 < p 1) (hs : Real.sin (p 2) ≠ 0) (h0 : ρ (p 1) ≠ 0) :
    (∀ j, covDiv (star ν lam) (rest ν lam ρ 0) j p = 0) ↔ deriv ν (p 1) = 0 := by
  rw [fluid_iff (P := 0) hν hl hρ (differentiableAt_const (0 : ℝ)) hr hs]
  have z : deriv (0 : ℝ → ℝ) (p 1) = 0 := deriv_const _ _
  rw [z, Pi.zero_apply, add_zero]
  constructor
  · intro h
    exact (mul_eq_zero.1 h.symm).resolve_left (neg_ne_zero.2 h0)
  · intro h
    rw [h, mul_zero]

/-- **Pressure sideways alone can hold it up.** -/
theorem side_holds (hν : DifferentiableAt ℝ ν (p 1)) (hl : DifferentiableAt ℝ lam (p 1)) (hρ : DifferentiableAt ℝ ρ (p 1)) (hS : DifferentiableAt ℝ S (p 1)) (hr : 0 < p 1) (hs : Real.sin (p 2) ≠ 0) :
    (∀ j, covDiv (star ν lam) (held ν lam ρ 0 S) j p = 0) ↔ 2 * S (p 1) / p 1 = ρ (p 1) * deriv ν (p 1) := by
  rw [held_iff (P := 0) hν hl hρ (differentiableAt_const (0 : ℝ)) hS hr hs]
  have z : deriv (0 : ℝ → ℝ) (p 1) = 0 := deriv_const _ _
  rw [z, Pi.zero_apply]
  constructor <;> intro h
  · linear_combination -h
  · linear_combination -h

end RH.NightSpace.HeldStar

#print axioms RH.NightSpace.HeldStar.pressed_div
#print axioms RH.NightSpace.HeldStar.held_eq_rest
#print axioms RH.NightSpace.HeldStar.held_div
#print axioms RH.NightSpace.HeldStar.held_iff
#print axioms RH.NightSpace.HeldStar.fluid_iff
#print axioms RH.NightSpace.HeldStar.three_kept
#print axioms RH.NightSpace.HeldStar.dust_cannot_rest
#print axioms RH.NightSpace.HeldStar.side_holds
