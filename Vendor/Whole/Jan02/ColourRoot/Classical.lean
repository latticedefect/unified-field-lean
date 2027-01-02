import Vendor.Whole.Jan02.ColourRoot.Joint
import Vendor.Whole.Jan01.MatterFlow.Light

/-!
# Einstein's equations for a closed universe with an `SU(2)` field in it

`Jan01/MatterFlow/Light.lean` has the field of one colour along one side. Here all three colours are there, each along its own side, `A = Σ φ_i(t) σ^i T_i`, and they act on
each other.

* **`strength_all`**: the electric part along the side `i` is `φ_i'`, the magnetic part `B_i = φ_i − φ_j φ_k` (`mag`): the second term is the commutator.
* **`stress_all`**: the stress of the field is diagonal in the three forms.
* **`einstein_colour_iff`**: Einstein's equations with the field, a fluid and `Λ`. The constraint is
  `dewitt(b') + wallPot b + 2κ Σ_i load_i + … = 0` with `load_i = e^(2b_i) (π_i² + B_i²)/(2e²)`, `π_i = φ_i'/e^(2b_i)`.
* **`yangMills_colour_iff`**: the equations of the field are `π_i' = −(X_i B_i − X_j B_j φ_k − X_k B_k φ_j)`, `X_i = e^(2b_i)`: the motion for the energy `½ Σ X_i (π_i² + B_i²)`.
* **`field_wall`**: as a function of the sides, each term of the field is `e^(2b_i)` times something that is not negative: a wall on the plane `b_i = 0` of gravity's own
  `½ e^(4b_i)`, half as steep.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourRoot

open Filter Topology
open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.BianchiNine RH.GravityLaw.Friedmann RH.HalphenFlow RH.MatterFlow
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open RH.GaugeUniverse (Triplet strength raised IsYangMillsOn gaugeStress coordPartial_time_mul)
open Real (exp sin cos)
open scoped Matrix

/-! ## 1. The field -/

/-- The three colours, each along its own side. -/
def alongAll (φ : Fin 3 → ℝ → ℝ) : Triplet := fun i μ p => φ i (p 0) * coframe p i.succ μ

/-- The field of the colour `i` in the frame: `E` between time and the side `i`, `−B` between the other two. -/
def bx (i : Fin 3) (E B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, E, 0, 0; -E, 0, 0, 0; 0, 0, 0, -B; 0, 0, B, 0], !![0, 0, E, 0; 0, 0, 0, B; -E, 0, 0, 0; 0, -B, 0, 0],
    !![0, 0, 0, E; 0, 0, -B, 0; 0, B, 0, 0; -E, 0, 0, 0]] i

/-- The magnetic parts at the time `t`. -/
def magA (φ : Fin 3 → ℝ → ℝ) (i : Fin 3) (t : ℝ) : ℝ := mag i fun k => φ k t

/-- **The field strength.** -/
theorem strength_all {φ : Fin 3 → ℝ → ℝ} {x : Coord 4} (h : ∀ i, DifferentiableAt ℝ (φ i) (x 0)) (i : Fin 3) (μ ν : Fin 4) :
    strength (alongAll φ) i μ ν x = ((coframe x)ᵀ * bx i (deriv (φ i) (x 0)) (magA φ i (x 0)) * coframe x) μ ν := by
  have d : ∀ l j, coordPartial l (alongAll φ i j) x = (if l = 0 then deriv (φ i) (x 0) else 0) * coframe x i.succ j + φ i (x 0) * coframeD x l i.succ j := fun l j => by
    have e : alongAll φ i j = fun q : Coord 4 => φ i (q 0) * coframe q i.succ j := rfl
    rw [e, coordPartial_time_mul (h i) (diff_coframe x i.succ j) l, ← mpartial_coframe, mpartial_apply]
  have t := Real.sin_sq_add_cos_sq (x 3)
  rw [strength, d, d]
  simp only [alongAll, magA, mag, GaugeUniverse.cross]
  generalize deriv (φ i) (x 0) = E
  generalize h0 : φ 0 (x 0) = a
  generalize h1 : φ 1 (x 0) = b
  generalize h2 : φ 2 (x 0) = c
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [coframe, coframeD, bx, Matrix.mul_apply, Fin.sum_univ_four, h0, h1, h2] <;> grind

/-! ## 2. Its stress -/

/-- `F g⁻¹ Fᵀ` in the frame, for the colour `i`. -/
def sqa (D : Fin 4 → ℝ) (i : Fin 3) (E B : ℝ) : Fin 4 → ℝ :=
  ![![E ^ 2 / D 1, E ^ 2 / D 0, B ^ 2 / D 3, B ^ 2 / D 2], ![E ^ 2 / D 2, B ^ 2 / D 3, E ^ 2 / D 0, B ^ 2 / D 1], ![E ^ 2 / D 3, B ^ 2 / D 2, B ^ 2 / D 1, E ^ 2 / D 0]] i

/-- The weights of the stress. -/
def lwa (e : ℝ) (D : Fin 4 → ℝ) (E B : Fin 3 → ℝ) (a : Fin 4) : ℝ :=
  1 / e ^ 2 * (∑ i, sqa D i (E i) (B i) a - 1 / 4 * (∑ i, ∑ c, sqa D i (E i) (B i) c / D c) * D a)

theorem bx_sq (D : Fin 4 → ℝ) (i : Fin 3) (E B : ℝ) : bx i E B * Matrix.diagonal (fun a => (D a)⁻¹) * (bx i E B)ᵀ = Matrix.diagonal (sqa D i E B) := by
  ext k j
  have e : (bx i E B * Matrix.diagonal (fun a => (D a)⁻¹) * (bx i E B)ᵀ) k j = ∑ l, bx i E B k l * (D l)⁻¹ * bx i E B j l := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [e, Fin.sum_univ_four, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [bx, sqa] <;> try (rw [div_eq_mul_inv]; ring)

/-- **The stress of the field**, on any metric with the weights `D`. -/
theorem stress_all {g : MetricField 4} {D : Fin 4 → ℝ} {φ : Fin 3 → ℝ → ℝ} {x : Coord 4} (hs : sin (x 1) ≠ 0) (hD : ∀ a, D a ≠ 0) (hg : g x = fr D x)
    (h : ∀ i, DifferentiableAt ℝ (φ i) (x 0)) (e : ℝ) (μ ν : Fin 4) :
    gaugeStress e g (alongAll φ) x μ ν = fr (lwa e D (fun i => deriv (φ i) (x 0)) fun i => magA φ i (x 0)) x μ ν := by
  set F : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun i => (coframe x)ᵀ * bx i (deriv (φ i) (x 0)) (magA φ i (x 0)) * coframe x with hF
  set q : Fin 3 → Fin 4 → ℝ := fun i => sqa D i (deriv (φ i) (x 0)) (magA φ i (x 0)) with hq
  set G := (fr D x)⁻¹ with hG
  have e1 : ∀ μ α ν β, ∑ i, strength (alongAll φ) i μ α x * strength (alongAll φ) i ν β x = ∑ i, F i μ α * F i ν β := fun μ α ν β => by simp only [strength_all h, hF]
  have e2 : ∀ i, F i * G * (F i)ᵀ = fr (q i) x := fun i => by
    have c1 := coframe_mul_frameVec hs
    have c2 : (frameVec x)ᵀ * (coframe x)ᵀ = 1 := by rw [← Matrix.transpose_mul, c1, Matrix.transpose_one]
    rw [hG, inv_fr hs hD, hF, fr, hq]
    simp only
    rw [← bx_sq]
    generalize bx i (deriv (φ i) (x 0)) (magA φ i (x 0)) = M
    calc _ = (coframe x)ᵀ * M * (coframe x * frameVec x) * Matrix.diagonal (fun a => (D a)⁻¹) * ((frameVec x)ᵀ * (coframe x)ᵀ) * Mᵀ * coframe x := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [c1, c2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have e3 : ∀ i μ ν, ∑ α, ∑ β, G α β * (F i μ α * F i ν β) = fr (q i) x μ ν := fun i μ ν => by
    rw [← e2, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e4 : ∀ i, ∑ α, ∑ β, ∑ γ, ∑ δ, G α γ * G β δ * (F i α β * F i γ δ) = ∑ c, q i c / D c := fun i => by
    rw [← trace_fr hs hD]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← e3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun δ _ => by ring
  have e5 : ∑ α, ∑ β, G α β * ∑ i, F i μ α * F i ν β = ∑ i, fr (q i) x μ ν := by
    simp only [← e3, Fin.sum_univ_three, mul_add, Finset.sum_add_distrib]
  have e6 : ∑ α, ∑ β, ∑ γ, ∑ δ, G α γ * G β δ * ∑ i, F i α β * F i γ δ = ∑ i, ∑ c, q i c / D c := by
    simp only [← e4, Fin.sum_univ_three, mul_add, Finset.sum_add_distrib]
  rw [gaugeStress, Matrix.of_apply]
  simp only [e1, inverseMetric, hg]
  rw [← hG, e5, e6]
  simp only [fr_apply]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ∑ c, q i c / D c := ⟨_, rfl⟩
  have e7 : ∀ a, lwa e D (fun i => deriv (φ i) (x 0)) (fun i => magA φ i (x 0)) a = 1 / e ^ 2 * (∑ i, q i a - 1 / 4 * S * D a) := fun a => by rw [hS]; rfl
  simp only [e7, ← hS]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]; ring

/-! ## 3. Einstein's equations -/

/-- What the field carries along the side `i`: `π_i = φ_i'/X_i`. -/
def fluxA (b φ : Fin 3 → ℝ → ℝ) (i : Fin 3) (t : ℝ) : ℝ := deriv (φ i) t / exp (2 * b i t)

/-- The load of the field along the side `i`. -/
def loadA (e : ℝ) (b φ : Fin 3 → ℝ → ℝ) (i : Fin 3) (t : ℝ) : ℝ := exp (2 * b i t) * (magA φ i t ^ 2 + fluxA b φ i t ^ 2) / (2 * e ^ 2)

/-- **The wall of the field**: along each side `e^(2b_i)` times something that is not negative. -/
theorem field_wall (e : ℝ) (b φ : Fin 3 → ℝ → ℝ) (i : Fin 3) (t : ℝ) :
    loadA e b φ i t = exp (2 * b i t) * ((magA φ i t ^ 2 + fluxA b φ i t ^ 2) / (2 * e ^ 2)) ∧ 0 ≤ (magA φ i t ^ 2 + fluxA b φ i t ^ 2) / (2 * e ^ 2) :=
  ⟨by rw [loadA, mul_div_assoc], by positivity⟩

/-- The colour `i` pulls its own side in and pushes the other two out. -/
def sd (i k : Fin 3) : ℝ := if i = k then -1 else 1

theorem sd_zero : sd 0 0 = -1 ∧ sd 1 0 = 1 ∧ sd 2 0 = 1 := ⟨if_pos rfl, if_neg (by decide), if_neg (by decide)⟩
theorem sd_one : sd 0 1 = 1 ∧ sd 1 1 = -1 ∧ sd 2 1 = 1 := ⟨if_neg (by decide), if_pos rfl, if_neg (by decide)⟩
theorem sd_two : sd 0 2 = 1 ∧ sd 1 2 = 1 ∧ sd 2 2 = -1 := ⟨if_neg (by decide), if_neg (by decide), if_pos rfl⟩

theorem lwa_gw {e : ℝ} (he : e ≠ 0) (b φ : Fin 3 → ℝ → ℝ) (t : ℝ) :
    lwa e (gw b t) (fun i => deriv (φ i) t) (fun i => magA φ i t) 0 = ∑ i, loadA e b φ i t ∧
      ∀ k : Fin 3, lwa e (gw b t) (fun i => deriv (φ i) t) (fun i => magA φ i t) k.succ = (∑ i, sd i k * loadA e b φ i t) / exp (2 * ∑ k, b k t) * gw b t k.succ := by
  obtain ⟨g0, g1, g2, g3⟩ := gw_zero b t
  have hZ := exp_two_sum fun k => b k t
  simp only [hZ]
  simp only [lwa, loadA, fluxA, Fin.sum_univ_three, Fin.sum_univ_four, sqa, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, g0, g1, g2, g3]
  generalize magA φ 0 t = B0
  generalize magA φ 1 t = B1
  generalize magA φ 2 t = B2
  generalize deriv (φ 0) t = E0
  generalize deriv (φ 1) t = E1
  generalize deriv (φ 2) t = E2
  have h0 := Real.exp_ne_zero (2 * b 0 t)
  have h1 := Real.exp_ne_zero (2 * b 1 t)
  have h2 := Real.exp_ne_zero (2 * b 2 t)
  generalize exp (2 * b 0 t) = X at *
  generalize exp (2 * b 1 t) = Y at *
  generalize exp (2 * b 2 t) = W at *
  refine ⟨?_, fun k => ?_⟩
  · field_simp; ring
  · fin_cases k
    · simp only [Fin.zero_eta, show (Fin.succ 0 : Fin 4) = 1 from rfl, sd_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, g1]
      field_simp; ring
    · simp only [Fin.mk_one, show (Fin.succ 1 : Fin 4) = 2 from rfl, sd_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, g2]
      field_simp; ring
    · simp only [Fin.reduceFinMk, show (Fin.succ 2 : Fin 4) = 3 from rfl, sd_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, g3]
      field_simp; ring

/-- **Einstein's equations of the closed universe with the three colours, a fluid and `Λ`.** -/
theorem einstein_colour_iff {b φ : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) I) {e : ℝ} (he : e ≠ 0)
    (κ Λ : ℝ) (ρ P : ℝ → ℝ) :
    EinsteinEquation (mixmasterMetric b) Λ κ (fun p => gaugeStress e (mixmasterMetric b) (alongAll φ) p + fluid b ρ P p) (eulerSlab I) ↔ ∀ t ∈ I,
      dewitt (fun i => deriv (b i) t) + wallPot (fun k => b k t) + 2 * exp (2 * ∑ k, b k t) * (κ * ρ t + Λ) + 2 * κ * ∑ i, loadA e b φ i t = 0 ∧
        ∀ k, deriv (deriv (b k)) t = wallForce (fun k => b k t) k + push κ Λ (ρ t) (P t) (fun k => b k t) + κ * ∑ i, sd i k * loadA e b φ i t := by
  rw [← forall_eulerSlab]
  refine forall₂_congr fun x hx => ?_
  have hn := hI.mem_nhds hx.1
  have hc : ∀ i, ContDiffAt ℝ 2 (b i) (x 0) := fun i => (hb i).contDiffAt hn
  have hNc : ContDiffAt ℝ 2 (fun t => exp (∑ i, b i t)) (x 0) := (ContDiffAt.sum fun i _ => hc i).exp
  have hr : ∀ k j, ricci (mixmasterMetric b) k j x = fr (ricFrame (fun t => exp (∑ i, b i t)) b (x 0)) x k j := fun k j => by
    rw [fr_apply, mixmasterMetric, ricci_bianchiNine hNc (Real.exp_ne_zero _) hx.2 hc]
  have hT : ∀ k j, (gaugeStress e (mixmasterMetric b) (alongAll φ) x + fluid b ρ P x) k j =
      fr (fun a => lwa e (gw b (x 0)) (fun i => deriv (φ i) (x 0)) (fun i => magA φ i (x 0)) a + tw b ρ P (x 0) a) x k j := fun k j => by
    rw [Matrix.add_apply, stress_all hx.2 (gw_ne b _) (metric_fr b x) (fun i => ((hφ i).contDiffAt hn).differentiableAt (by norm_num)), fluid_fr, fr_apply, fr_apply, fr_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [einstein_weights hx.2 (gw_ne b (x 0)) (metric_fr b x) hr hT]
  have hd : deriv (fun t => exp (∑ i, b i t)) (x 0) / exp (∑ i, b i (x 0)) = ∑ i, deriv (b i) (x 0) := by
    have h2 : HasDerivAt (fun t => ∑ i, b i t) (∑ i, deriv (b i) (x 0)) (x 0) := HasDerivAt.fun_sum fun i _ => ((hc i).differentiableAt (by norm_num)).hasDerivAt
    rw [h2.exp.deriv]; field_simp
  have hZ := Real.exp_ne_zero (2 * ∑ k, b k (x 0))
  have e2 := exp_sq_sum fun k => b k (x 0)
  have rs : ∀ i, ricSpace (fun t => exp (∑ i, b i t)) b (x 0) i = exp (2 * b i (x 0)) / exp (2 * ∑ k, b k (x 0)) * (deriv (deriv (b i)) (x 0) - wallForce (fun k => b k (x 0)) i) := fun i => by
    rw [ricSpace, hd, e2, div_self hZ, sub_self, mul_zero, add_zero, one_mul]
  have r0 : ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 0 = -dewitt (fun i => deriv (b i) (x 0)) - ∑ i, deriv (deriv (b i)) (x 0) := by
    show ∑ i, (deriv (fun t => exp (∑ i, b i t)) (x 0) / exp (∑ i, b i (x 0)) * deriv (b i) (x 0) - deriv (b i) (x 0) ^ 2 - deriv (deriv (b i)) (x 0)) = _
    rw [hd, dewitt_eq]; simp only [Fin.sum_univ_three]; ring
  have r1 : ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 1 = ricSpace (fun t => exp (∑ i, b i t)) b (x 0) 0 := rfl
  have r2 : ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 2 = ricSpace (fun t => exp (∑ i, b i t)) b (x 0) 1 := rfl
  have r3 : ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 3 = ricSpace (fun t => exp (∑ i, b i t)) b (x 0) 2 := rfl
  obtain ⟨l0, l⟩ := lwa_gw he b φ (x 0)
  have l1 := l 0
  have l2 := l 1
  have l3 := l 2
  rw [show (Fin.succ 0 : Fin 4) = 1 from rfl] at l1
  rw [show (Fin.succ 1 : Fin 4) = 2 from rfl] at l2
  rw [show (Fin.succ 2 : Fin 4) = 3 from rfl] at l3
  have hsum : ∑ i, sd i 0 * loadA e b φ i (x 0) + ∑ i, sd i 1 * loadA e b φ i (x 0) + ∑ i, sd i 2 * loadA e b φ i (x 0) = ∑ i, loadA e b φ i (x 0) := by
    simp only [Fin.sum_univ_three, sd_zero, sd_one, sd_two]; ring
  rw [Fin.forall_fin_succ, all_three, all_three]
  generalize ∑ i, sd i 0 * loadA e b φ i (x 0) = u0 at *
  generalize ∑ i, sd i 1 * loadA e b φ i (x 0) = u1 at *
  generalize ∑ i, sd i 2 * loadA e b φ i (x 0) = u2 at *
  generalize ∑ i, loadA e b φ i (x 0) = u at *
  simp only [show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl, l0, l1, l2, l3, Fin.sum_univ_four, r1, r2, r3, rs]
  simp only [gw, tw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have key := solve_three (r := ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 0) (y₀ := deriv (deriv (b 0)) (x 0) - wallForce (fun k => b k (x 0)) 0)
    (y₁ := deriv (deriv (b 1)) (x 0) - wallForce (fun k => b k (x 0)) 1) (y₂ := deriv (deriv (b 2)) (x 0) - wallForce (fun k => b k (x 0)) 2)
    (d := dewitt fun i => deriv (b i) (x 0)) (f := wallPot fun k => b k (x 0)) (K₀ := κ * (P (x 0) * exp (2 * ∑ k, b k (x 0)) + u0))
    (K₁ := κ * (P (x 0) * exp (2 * ∑ k, b k (x 0)) + u1)) (K₂ := κ * (P (x 0) * exp (2 * ∑ k, b k (x 0)) + u2))
    (L := Λ * exp (2 * ∑ k, b k (x 0))) (M := κ * (u + ρ (x 0) * exp (2 * ∑ k, b k (x 0)))) (by rw [r0, ← sum_force]; simp only [Fin.sum_univ_three]; ring)
  have h0 := Real.exp_ne_zero (2 * b 0 (x 0))
  have h1 := Real.exp_ne_zero (2 * b 1 (x 0))
  have h2 := Real.exp_ne_zero (2 * b 2 (x 0))
  simp only [push]
  generalize ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 0 = r at *
  generalize exp (2 * ∑ k, b k (x 0)) = Z at *
  generalize exp (2 * b 0 (x 0)) = X at *
  generalize exp (2 * b 1 (x 0)) = Y at *
  generalize exp (2 * b 2 (x 0)) = W at *
  have tr : ∀ u v w : ℝ, r / -Z + X / Z * u / X + Y / Z * v / Y + W / Z * w / W = (-r + (u + v + w)) / Z := fun u v w => by field_simp; ring
  simp only [tr]
  have sid : ∀ {V : ℝ}, V ≠ 0 → ∀ y s σ : ℝ, (V / Z * y - 1 / 2 * (s / Z) * V + Λ * V = κ * (σ / Z * V + P (x 0) * V) ↔ y - 1 / 2 * s + Λ * Z = κ * (P (x 0) * Z + σ)) := fun {V} hV y s σ => by
    constructor <;> intro h
    · field_simp at h; linear_combination h / 2
    · field_simp; linear_combination 2 * h
  have top : ∀ s, (r - 1 / 2 * (s / Z) * -Z + Λ * -Z = κ * (u + ρ (x 0) * Z) ↔ r + 1 / 2 * s - Λ * Z = κ * (u + ρ (x 0) * Z)) := fun s => by
    have e : 1 / 2 * (s / Z) * -Z = -(1 / 2 * s) := by field_simp
    rw [e]; constructor <;> intro h <;> linarith
  rw [sid h0, sid h1, sid h2, top, key]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;> constructor <;> intro h
  · linear_combination h
  · linear_combination h
  all_goals first
    | linear_combination h + κ / 2 * hsum
    | linear_combination h - κ / 2 * hsum

end RH.ColourRoot

end

#print axioms RH.ColourRoot.einstein_colour_iff
