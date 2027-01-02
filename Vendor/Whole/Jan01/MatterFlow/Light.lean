import Vendor.Whole.Jan01.MatterFlow.Rest
import Vendor.Whole.Dec31.GaugeUniverse.Coupled

/-!
# A field along one side of the closed universe: one force, two laws, and a clock in the field

Tom, 2027-01-01: "chase it with a magnetic field in it". `OneForce.lean` has a fluid, which pushes the three sides equally. Here is a field with a direction: light in one colour of the tree's gauge field (`RH.GaugeUniverse.strength`, `IsYangMillsOn`, `gaugeStress`), with the potential `φ(t) σ¹` along the first side. Its magnetic part along that side is `φ`, its electric part `φ'`.

* `strength_along`, **`stress_along`**: the field and its stress on any metric that is diagonal in the three forms.
* **`maxwell_iff`**: Maxwell's equations on the closed universe are one: `(φ'/X)' = −X φ`, with `X = e^{2b₀}` the square of the side. **`field_turns`**: with `π = φ'/X` that is `φ' = Xπ`, `π' = −Xφ`, a clock that turns at the rate `X`. **`strength_kept`**: so `φ² + π²` never changes, whatever the universe does.
* **`einstein_light_iff`**: Einstein's equations with the field, a fluid and `Λ`: the field pushes its own side in and the other two out, by the same amount `κ load`, and `load = X (φ² + π²)/(2e²)`.
* **`flow_light_iff`**: the flow of space with the same source has the same force as its velocity, with the magnetic part alone, since space at rest has no electric part. **`field_flow_iff`**: and the field's own flow (`∂A = D F`, Yang and Mills's) is `φ' = −X² φ`.

**What it teaches.** In gravity the field turns at the rate `X` for ever; in the flow it fades at the rate `X²`. In `Rest.lean` the square of the rate held to first order near a point of rest. For the field it holds exactly, at every moment and for every shape of the universe.

**Triviality check.** The field of one constant direction on a homogeneous universe is known. The work is Maxwell's and Einstein's equations in the tree's coordinates.

**Not here.** Fields along more than one side, whose stress is not diagonal. That a purely magnetic field cannot stay: by `field_turns` it turns into an electric one and back, because on the closed universe its lines are curved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open Filter Topology
open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.BianchiNine RH.GravityLaw.Friedmann RH.HalphenFlow
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open RH.GaugeUniverse (Triplet strength raised IsYangMillsOn gaugeStress cross coordPartial_time_mul)
open Real (exp sin cos)
open scoped Matrix

/-! ## 1. The field -/

/-- The potential `φ(t) σ¹` in the first of three colours. -/
def alongSide (φ : ℝ → ℝ) : Triplet := fun i μ p => if i = 0 then φ (p 0) * coframe p 1 μ else 0

/-- The field in the frame `(dt, σ¹, σ², σ³)`: `E` between time and the first side, `−B` between the other two. -/
def box (E B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, E, 0, 0; -E, 0, 0, 0; 0, 0, 0, -B; 0, 0, B, 0]

theorem cross_one (u v : Fin 3 → ℝ) (hu : u 1 = 0 ∧ u 2 = 0) (hv : v 1 = 0 ∧ v 2 = 0) (i : Fin 3) : cross u v i = 0 := by
  obtain ⟨h1, h2⟩ := hu
  obtain ⟨h3, h4⟩ := hv
  fin_cases i <;> simp [cross, h1, h2, h3, h4]

theorem diff_coframe (x : Coord 4) (a c : Fin 4) : DifferentiableAt ℝ (fun q : Coord 4 => coframe q a c) x := by
  fin_cases a <;> fin_cases c <;> simp [coframe] <;> fun_prop

/-- **The field strength**: electric part `φ'`, magnetic part `φ`, both along the first side. -/
theorem strength_along {φ : ℝ → ℝ} {x : Coord 4} (h : DifferentiableAt ℝ φ (x 0)) (i : Fin 3) (μ ν : Fin 4) :
    strength (alongSide φ) i μ ν x = if i = 0 then ((coframe x)ᵀ * box (deriv φ (x 0)) (φ (x 0)) * coframe x) μ ν else 0 := by
  have hc : cross (fun a => alongSide φ a μ x) (fun a => alongSide φ a ν x) i = 0 := cross_one _ _ (by simp [alongSide]) (by simp [alongSide]) i
  rw [strength, hc, add_zero]
  by_cases hi : i = 0
  · subst hi
    have d : ∀ l j, coordPartial l (alongSide φ 0 j) x = (if l = 0 then deriv φ (x 0) else 0) * coframe x 1 j + φ (x 0) * coframeD x l 1 j := fun l j => by
      have e : alongSide φ 0 j = fun q : Coord 4 => φ (q 0) * coframe q 1 j := by funext q; simp [alongSide]
      rw [e, coordPartial_time_mul h (diff_coframe x 1 j) l, ← mpartial_coframe, mpartial_apply]
    rw [if_pos rfl, d, d]
    fin_cases μ <;> fin_cases ν <;> simp [coframe, coframeD, box, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · have e : ∀ j, alongSide φ i j = fun _ => 0 := fun j => by funext q; simp [alongSide, hi]
    rw [if_neg hi, e, e, coordPartial_const, coordPartial_const, sub_zero]

/-! ## 2. Its stress -/

/-- `F g⁻¹ Fᵀ` in the frame. -/
def sq (D : Fin 4 → ℝ) (E B : ℝ) : Fin 4 → ℝ := ![E ^ 2 / D 1, E ^ 2 / D 0, B ^ 2 / D 3, B ^ 2 / D 2]

/-- The weights of the stress of the field. -/
def lw (e : ℝ) (D : Fin 4 → ℝ) (E B : ℝ) (a : Fin 4) : ℝ := 1 / e ^ 2 * (sq D E B a - 1 / 4 * (∑ c, sq D E B c / D c) * D a)

theorem box_sq (D : Fin 4 → ℝ) (E B : ℝ) : box E B * Matrix.diagonal (fun a => (D a)⁻¹) * (box E B)ᵀ = Matrix.diagonal (sq D E B) := by
  ext i j
  have e : (box E B * Matrix.diagonal (fun a => (D a)⁻¹) * (box E B)ᵀ) i j = ∑ k, box E B i k * (D k)⁻¹ * box E B j k := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [e, Fin.sum_univ_four, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [box, sq] <;> try (rw [div_eq_mul_inv]; ring)

/-- **The stress of the field**, on any metric with the weights `D`. -/
theorem stress_along {g : MetricField 4} {D : Fin 4 → ℝ} {φ : ℝ → ℝ} {x : Coord 4} (hs : sin (x 1) ≠ 0) (hD : ∀ a, D a ≠ 0) (hg : g x = fr D x) (h : DifferentiableAt ℝ φ (x 0)) (e : ℝ) (μ ν : Fin 4) :
    gaugeStress e g (alongSide φ) x μ ν = fr (lw e D (deriv φ (x 0)) (φ (x 0))) x μ ν := by
  set F := (coframe x)ᵀ * box (deriv φ (x 0)) (φ (x 0)) * coframe x with hF
  set G := (fr D x)⁻¹ with hG
  have e1 : ∀ μ α ν β, ∑ i, strength (alongSide φ) i μ α x * strength (alongSide φ) i ν β x = F μ α * F ν β := fun μ α ν β => by
    simp only [strength_along h, Fin.sum_univ_three]; simp [hF]
  have e2 : F * G * Fᵀ = fr (sq D (deriv φ (x 0)) (φ (x 0))) x := by
    have c1 := coframe_mul_frameVec hs
    have c2 : (frameVec x)ᵀ * (coframe x)ᵀ = 1 := by rw [← Matrix.transpose_mul, c1, Matrix.transpose_one]
    rw [hG, inv_fr hs hD, hF, fr, ← box_sq]
    calc _ = (coframe x)ᵀ * box (deriv φ (x 0)) (φ (x 0)) * (coframe x * frameVec x) * Matrix.diagonal (fun a => (D a)⁻¹) * ((frameVec x)ᵀ * (coframe x)ᵀ) * (box (deriv φ (x 0)) (φ (x 0)))ᵀ * coframe x := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [c1, c2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have e3 : ∀ μ ν, ∑ α, ∑ β, G α β * (F μ α * F ν β) = fr (sq D (deriv φ (x 0)) (φ (x 0))) x μ ν := fun μ ν => by
    rw [← e2, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e4 : ∑ α, ∑ β, ∑ γ, ∑ δ, G α γ * G β δ * (F α β * F γ δ) = ∑ c, sq D (deriv φ (x 0)) (φ (x 0)) c / D c := by
    rw [← trace_fr hs hD]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← e3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun δ _ => by ring
  rw [gaugeStress, Matrix.of_apply]
  simp only [e1, inverseMetric, hg]
  rw [← hG, e3, e4, fr_apply, fr_apply, fr_apply]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ c, sq D (deriv φ (x 0)) (φ (x 0)) c / D c := ⟨_, rfl⟩
  simp only [lw, ← hS]
  simp only [Fin.sum_univ_four]; ring

/-! ## 3. Maxwell's equations -/

theorem det_fr (D : Fin 4 → ℝ) (x : Coord 4) : (fr D x).det = sin (x 1) ^ 2 * (D 0 * D 1 * D 2 * D 3) := by
  rw [fr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_coframe, Matrix.det_diagonal, Fin.prod_univ_four]; ring

/-- The field with its indices raised, as a density, in the coordinates: `P` the electric and `B` the magnetic part. -/
def tab (P B : ℝ → ℝ) (μ ν : Fin 4) (q : Coord 4) : ℝ :=
  !![0, P (q 0) * sin (q 1) * cos (q 3), P (q 0) * 1 * sin (q 3), -P (q 0) * cos (q 1) * sin (q 3);
    -P (q 0) * sin (q 1) * cos (q 3), 0, 0, B (q 0) * sin (q 1) * sin (q 3);
    -P (q 0) * 1 * sin (q 3), 0, 0, -B (q 0) * 1 * cos (q 3);
    P (q 0) * cos (q 1) * sin (q 3), -B (q 0) * sin (q 1) * sin (q 3), B (q 0) * 1 * cos (q 3), 0] μ ν

theorem tab_eq (P B : ℝ → ℝ) {q : Coord 4} (hs : sin (q 1) ≠ 0) (μ ν : Fin 4) : tab P B μ ν q = sin (q 1) * (frameVec q * box (P (q 0)) (B (q 0)) * (frameVec q)ᵀ) μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [tab, frameVec, box, Matrix.mul_apply, Fin.sum_univ_four] <;> (try field_simp) <;> (try ring) <;> (try exact Or.inr trivial)

/-- The derivative of a product of functions of `t`, `θ` and `ψ`. -/
theorem pd_three {T U V : ℝ → ℝ} {x : Coord 4} (hT : DifferentiableAt ℝ T (x 0)) (hU : DifferentiableAt ℝ U (x 1)) (hV : DifferentiableAt ℝ V (x 3)) (l : Fin 4) :
    coordPartial l (fun q : Coord 4 => T (q 0) * U (q 1) * V (q 3)) x = (if l = 0 then deriv T (x 0) else 0) * U (x 1) * V (x 3) + T (x 0) * (if l = 1 then deriv U (x 1) else 0) * V (x 3) + T (x 0) * U (x 1) * (if l = 3 then deriv V (x 3) else 0) := by
  have c : ∀ {f : ℝ → ℝ} {k : Fin 4}, DifferentiableAt ℝ f (x k) → DifferentiableAt ℝ (fun q : Coord 4 => f (q k)) x := fun {f k} h => DifferentiableAt.comp (f := fun q : Coord 4 => q k) (g := f) x h (differentiableAt_apply k x)
  rw [coordPartial_mul ((c hT).fun_mul (c hU)) (c hV), coordPartial_mul (c hT) (c hU), coordPartial_coord_fun, coordPartial_coord_fun, coordPartial_coord_fun]
  ring

/-- **The divergence of the field** is `(P' − B)` times the first side's own direction. -/
theorem div_tab {P B : ℝ → ℝ} {x : Coord 4} (hP : DifferentiableAt ℝ P (x 0)) (hB : DifferentiableAt ℝ B (x 0)) (ν : Fin 4) :
    ∑ μ, coordPartial μ (tab P B μ ν) x = (deriv P (x 0) - B (x 0)) * (![0, sin (x 1) * cos (x 3), sin (x 3), -(cos (x 1) * sin (x 3))] : Fin 4 → ℝ) ν := by
  have hs : ∀ t, DifferentiableAt ℝ sin t := fun t => Real.differentiableAt_sin
  have hc : ∀ t, DifferentiableAt ℝ cos t := fun t => Real.differentiableAt_cos
  have h1 : ∀ t, DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) t := fun t => differentiableAt_const _
  have hP' : DifferentiableAt ℝ (fun t => -P t) (x 0) := hP.fun_neg
  have hB' : DifferentiableAt ℝ (fun t => -B t) (x 0) := hB.fun_neg
  have dP : deriv (fun t => -P t) (x 0) = -deriv P (x 0) := deriv.fun_neg
  have dB : deriv (fun t => -B t) (x 0) = -deriv B (x 0) := deriv.fun_neg
  have z : ∀ l, coordPartial l (fun _ : Coord 4 => (0 : ℝ)) x = 0 := fun l => coordPartial_const _ _ _
  rw [Fin.sum_univ_four]
  fin_cases ν
  · have e0 : tab P B 0 0 = fun _ => 0 := rfl
    have e1 : tab P B 1 0 = fun q => (fun t => -P t) (q 0) * sin (q 1) * cos (q 3) := rfl
    have e2 : tab P B 2 0 = fun q => (fun t => -P t) (q 0) * (fun _ => 1) (q 1) * sin (q 3) := rfl
    have e3 : tab P B 3 0 = fun q => P (q 0) * cos (q 1) * sin (q 3) := rfl
    simp only [Fin.zero_eta, e0, e1, e2, e3]
    rw [z, pd_three hP' (hs _) (hc _), pd_three hP' (h1 _) (hs _), pd_three hP (hc _) (hs _)]
    simp [Real.deriv_sin, Real.deriv_cos]; try ring
  · have e0 : tab P B 0 1 = fun q => P (q 0) * sin (q 1) * cos (q 3) := rfl
    have e1 : tab P B 1 1 = fun _ => 0 := rfl
    have e2 : tab P B 2 1 = fun _ => 0 := rfl
    have e3 : tab P B 3 1 = fun q => (fun t => -B t) (q 0) * sin (q 1) * sin (q 3) := rfl
    simp only [Fin.mk_one, e0, e1, e2, e3]
    rw [z, z, pd_three hP (hs _) (hc _), pd_three hB' (hs _) (hs _)]
    simp [Real.deriv_sin, Real.deriv_cos]; ring
  · have e0 : tab P B 0 2 = fun q => P (q 0) * (fun _ => 1) (q 1) * sin (q 3) := rfl
    have e1 : tab P B 1 2 = fun _ => 0 := rfl
    have e2 : tab P B 2 2 = fun _ => 0 := rfl
    have e3 : tab P B 3 2 = fun q => B (q 0) * (fun _ => 1) (q 1) * cos (q 3) := rfl
    simp only [Fin.reduceFinMk, e0, e1, e2, e3]
    rw [z, z, pd_three hP (h1 _) (hs _), pd_three hB (h1 _) (hc _)]
    simp [Real.deriv_sin, Real.deriv_cos]; ring
  · have e0 : tab P B 0 3 = fun q => (fun t => -P t) (q 0) * cos (q 1) * sin (q 3) := rfl
    have e1 : tab P B 1 3 = fun q => B (q 0) * sin (q 1) * sin (q 3) := rfl
    have e2 : tab P B 2 3 = fun q => (fun t => -B t) (q 0) * (fun _ => 1) (q 1) * cos (q 3) := rfl
    have e3 : tab P B 3 3 = fun _ => 0 := rfl
    simp only [Fin.reduceFinMk, e0, e1, e2, e3]
    rw [z, pd_three hP' (hc _) (hs _), pd_three hB (hs _) (hs _), pd_three hB' (h1 _) (hc _)]
    simp [Real.deriv_sin, Real.deriv_cos, dP]; ring

/-- The field with raised indices, on a metric with the weights `D`. -/
theorem raised_along {g : MetricField 4} {D : Fin 4 → ℝ} {φ : ℝ → ℝ} {x : Coord 4} (hs : sin (x 1) ≠ 0) (hD : ∀ a, D a ≠ 0) (hg : g x = fr D x) (h : DifferentiableAt ℝ φ (x 0)) (i : Fin 3) (μ ν : Fin 4) :
    raised g (alongSide φ) i μ ν x = if i = 0 then |sin (x 1)| * √|D 0 * D 1 * D 2 * D 3| * (frameVec x * box (deriv φ (x 0) / (D 0 * D 1)) (φ (x 0) / (D 2 * D 3)) * (frameVec x)ᵀ) μ ν else 0 := by
  have hdet : √|(g x).det| = |sin (x 1)| * √|D 0 * D 1 * D 2 * D 3| := by rw [hg, det_fr, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_pow, Real.sqrt_sq (abs_nonneg _)]
  rw [raised, hdet]
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    congr 1
    set F := (coframe x)ᵀ * box (deriv φ (x 0)) (φ (x 0)) * coframe x with hF
    have e1 : ∀ α β, strength (alongSide φ) 0 α β x = F α β := fun α β => by rw [strength_along h, if_pos rfl]
    have e2 : ∑ α, ∑ β, inverseMetric g x μ α * inverseMetric g x ν β * strength (alongSide φ) 0 α β x = ((fr D x)⁻¹ * F * ((fr D x)⁻¹)ᵀ) μ ν := by
      simp only [e1, inverseMetric, hg, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have c1 := coframe_mul_frameVec hs
    have c2 : (frameVec x)ᵀ * (coframe x)ᵀ = 1 := by rw [← Matrix.transpose_mul, c1, Matrix.transpose_one]
    have e3 : Matrix.diagonal (fun a => (D a)⁻¹) * box (deriv φ (x 0)) (φ (x 0)) * Matrix.diagonal (fun a => (D a)⁻¹) = box (deriv φ (x 0) / (D 0 * D 1)) (φ (x 0) / (D 2 * D 3)) := by
      have h0 := hD 0
      have h1 := hD 1
      have h2 := hD 2
      have h3 := hD 3
      ext a b
      fin_cases a <;> fin_cases b <;> simp [box, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> field_simp
    rw [e2, ← e3, inv_fr hs hD, hF]
    have e4 : frameVec x * Matrix.diagonal (fun a => (D a)⁻¹) * (frameVec x)ᵀ * ((coframe x)ᵀ * box (deriv φ (x 0)) (φ (x 0)) * coframe x) * (frameVec x * Matrix.diagonal (fun a => (D a)⁻¹) * (frameVec x)ᵀ)ᵀ =
        frameVec x * Matrix.diagonal (fun a => (D a)⁻¹) * ((frameVec x)ᵀ * (coframe x)ᵀ) * box (deriv φ (x 0)) (φ (x 0)) * (coframe x * frameVec x) * Matrix.diagonal (fun a => (D a)⁻¹) * (frameVec x)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [e4, c1, c2]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  · rw [if_neg hi]
    have e : ∀ α β, strength (alongSide φ) i α β x = 0 := fun α β => by rw [strength_along h, if_neg hi]
    simp [e]

/-- What the field carries between time and its side: `π = φ'/X`. -/
def flux (b : Fin 3 → ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := deriv φ t / exp (2 * b 0 t)

theorem box_mul (c E B : ℝ) (M N : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : c * (M * box E B * N) μ ν = (M * box (c * E) (c * B) * N) μ ν := by
  have e : box (c * E) (c * B) = c • box E B := by ext i j; fin_cases i <;> fin_cases j <;> simp [box]
  rw [e, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

theorem gw_zero (b : Fin 3 → ℝ → ℝ) (t : ℝ) : gw b t 0 = -(exp (2 * b 0 t) * exp (2 * b 1 t) * exp (2 * b 2 t)) ∧ gw b t 1 = exp (2 * b 0 t) ∧ gw b t 2 = exp (2 * b 1 t) ∧ gw b t 3 = exp (2 * b 2 t) :=
  ⟨by rw [← exp_two_sum fun k => b k t]; rfl, rfl, rfl, rfl⟩

/-- The field with raised indices on the closed universe is the table with `−π` and `Xφ`, up to the sign of `sin θ`. -/
theorem raised_universe {b : Fin 3 → ℝ → ℝ} {φ : ℝ → ℝ} {q : Coord 4} (hs : sin (q 1) ≠ 0) (h : DifferentiableAt ℝ φ (q 0)) (i : Fin 3) (μ ν : Fin 4) :
    raised (mixmasterMetric b) (alongSide φ) i μ ν q = if i = 0 then |sin (q 1)| / sin (q 1) * tab (fun t => -flux b φ t) (fun t => exp (2 * b 0 t) * φ t) μ ν q else 0 := by
  rw [raised_along hs (gw_ne b _) (metric_fr b q) h]
  by_cases hi : i = 0
  · rw [if_pos hi, if_pos hi, tab_eq _ _ hs, mul_assoc, box_mul]
    obtain ⟨g0, g1, g2, g3⟩ := gw_zero b (q 0)
    have p0 := Real.exp_pos (2 * b 0 (q 0))
    have p1 := Real.exp_pos (2 * b 1 (q 0))
    have p2 := Real.exp_pos (2 * b 2 (q 0))
    have hZ : √|gw b (q 0) 0 * gw b (q 0) 1 * gw b (q 0) 2 * gw b (q 0) 3| = exp (2 * b 0 (q 0)) * exp (2 * b 1 (q 0)) * exp (2 * b 2 (q 0)) := by
      rw [g0, g1, g2, g3, show -(exp (2 * b 0 (q 0)) * exp (2 * b 1 (q 0)) * exp (2 * b 2 (q 0))) * exp (2 * b 0 (q 0)) * exp (2 * b 1 (q 0)) * exp (2 * b 2 (q 0)) = -(exp (2 * b 0 (q 0)) * exp (2 * b 1 (q 0)) * exp (2 * b 2 (q 0))) ^ 2 by ring, abs_neg, abs_sq, Real.sqrt_sq (by positivity)]
    have a1 : √|gw b (q 0) 0 * gw b (q 0) 1 * gw b (q 0) 2 * gw b (q 0) 3| * (deriv φ (q 0) / (gw b (q 0) 0 * gw b (q 0) 1)) = -flux b φ (q 0) := by
      rw [hZ, g0, g1, flux]; field_simp
    have a2 : √|gw b (q 0) 0 * gw b (q 0) 1 * gw b (q 0) 2 * gw b (q 0) 3| * (φ (q 0) / (gw b (q 0) 2 * gw b (q 0) 3)) = exp (2 * b 0 (q 0)) * φ (q 0) := by
      rw [hZ, g2, g3]; field_simp
    rw [a1, a2]; field_simp
  · rw [if_neg hi, if_neg hi]

/-- Near a point where `sin θ ≠ 0` its sign does not change. -/
theorem sign_near {x : Coord 4} (hs : sin (x 1) ≠ 0) : ∀ᶠ q : Coord 4 in 𝓝 x, sin (q 1) ≠ 0 ∧ |sin (q 1)| / sin (q 1) = |sin (x 1)| / sin (x 1) := by
  have hc : ContinuousAt (fun q : Coord 4 => sin (q 1)) x := (Real.continuous_sin.comp (continuous_apply (1 : Fin 4))).continuousAt
  rcases lt_or_gt_of_ne hs with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with q hq
    exact ⟨hq.ne, by rw [abs_of_neg hq, abs_of_neg h, neg_div, neg_div, div_self hq.ne, div_self h.ne]⟩
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with q hq
    exact ⟨hq.ne', by rw [abs_of_pos hq, abs_of_pos h, div_self hq.ne', div_self h.ne']⟩

section maxwell
variable {b : Fin 3 → ℝ → ℝ} {φ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) (hφ : ContDiffOn ℝ 2 φ I)
include hI hb hφ

theorem diff_field {t : ℝ} (ht : t ∈ I) : DifferentiableAt ℝ φ t ∧ DifferentiableAt ℝ (flux b φ) t ∧ DifferentiableAt ℝ (fun t => exp (2 * b 0 t) * φ t) t := by
  have hn := hI.mem_nhds ht
  have h1 := (hφ.contDiffAt hn).differentiableAt (by norm_num)
  have h2 := RH.GravityLaw.Kasner.differentiableAt_deriv (hφ.contDiffAt hn)
  have h3 : DifferentiableAt ℝ (fun t => exp (2 * b 0 t)) t := ((((hb 0).contDiffAt hn).differentiableAt (by norm_num)).const_mul 2).exp
  exact ⟨h1, h2.fun_div h3 (Real.exp_ne_zero _), h3.fun_mul h1⟩

/-- **Maxwell's equations for the field are one**: `(φ'/X)' = −X φ`, `X = e^{2b₀}`. -/
theorem maxwell_iff : IsYangMillsOn (mixmasterMetric b) (alongSide φ) (eulerSlab I) ↔ ∀ t ∈ I, deriv (flux b φ) t = -(exp (2 * b 0 t) * φ t) := by
  rw [← forall_eulerSlab]
  refine forall₂_congr fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := diff_field hI hb hφ hx.1
  have near : ∀ᶠ q : Coord 4 in 𝓝 x, (sin (q 1) ≠ 0 ∧ |sin (q 1)| / sin (q 1) = |sin (x 1)| / sin (x 1)) ∧ q 0 ∈ I := (sign_near hx.2).and ((continuous_apply (0 : Fin 4)).continuousAt.eventually (hI.mem_nhds hx.1))
  have hr : ∀ (i : Fin 3) (μ ν : Fin 4), raised (mixmasterMetric b) (alongSide φ) i μ ν =ᶠ[𝓝 x] fun q => if i = 0 then |sin (x 1)| / sin (x 1) * tab (fun t => -flux b φ t) (fun t => exp (2 * b 0 t) * φ t) μ ν q else 0 := fun i μ ν => by
    filter_upwards [near] with q hq
    rw [raised_universe hq.1.1 (diff_field hI hb hφ hq.2).1, hq.1.2]
  have hc : ∀ (i : Fin 3) (μ ν : Fin 4), cross (fun a => alongSide φ a μ x) (fun a => raised (mixmasterMetric b) (alongSide φ) a μ ν x) i = 0 := fun i μ ν =>
    cross_one _ _ (by simp [alongSide]) ⟨by rw [(hr 1 μ ν).eq_of_nhds]; simp, by rw [(hr 2 μ ν).eq_of_nhds]; simp⟩ i
  have hsum : ∀ (i : Fin 3) (ν : Fin 4), ∑ μ, (coordPartial μ (raised (mixmasterMetric b) (alongSide φ) i μ ν) x + cross (fun a => alongSide φ a μ x) (fun a => raised (mixmasterMetric b) (alongSide φ) a μ ν x) i) =
      if i = 0 then |sin (x 1)| / sin (x 1) * ((-deriv (flux b φ) (x 0) - exp (2 * b 0 (x 0)) * φ (x 0)) * (![0, sin (x 1) * cos (x 3), sin (x 3), -(cos (x 1) * sin (x 3))] : Fin 4 → ℝ) ν) else 0 := fun i ν => by
    simp only [hc, add_zero]
    by_cases hi : i = 0
    · have d := div_tab (P := fun t => -flux b φ t) (B := fun t => exp (2 * b 0 t) * φ t) (x := x) h2.fun_neg h3 ν
      rw [deriv.fun_neg] at d
      rw [if_pos hi, ← d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [coordPartial_congr (hr i μ ν)]
      simp only [hi, if_true]
      exact coordPartial_const_mul _ _ _ _
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun μ _ => ?_
      rw [coordPartial_congr (hr i μ ν)]
      simp only [hi, if_false]
      exact coordPartial_const _ _ _
  simp only [hsum]
  have hσ : |sin (x 1)| / sin (x 1) ≠ 0 := div_ne_zero (abs_ne_zero.2 hx.2) hx.2
  constructor
  · intro h
    have e1 := h 0 1
    have e2 := h 0 2
    simp only [if_true, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero] at e1 e2
    have e1' := (mul_eq_zero.1 e1).resolve_left hσ
    have e2' := (mul_eq_zero.1 e2).resolve_left hσ
    by_contra hne
    have hk : -deriv (flux b φ) (x 0) - exp (2 * b 0 (x 0)) * φ (x 0) ≠ 0 := fun h0 => hne (by linarith)
    have c0 : cos (x 3) = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 e1').resolve_left hk)).resolve_left hx.2
    have s0 : sin (x 3) = 0 := (mul_eq_zero.1 e2').resolve_left hk
    have := Real.sin_sq_add_cos_sq (x 3)
    rw [c0, s0] at this; norm_num at this
  · intro h i ν
    split_ifs
    · rw [h]; ring
    · rfl

/-- **The field turns like a clock** at the rate `X`, between its magnetic part `φ` and its electric part `π`. -/
theorem field_turns (h : IsYangMillsOn (mixmasterMetric b) (alongSide φ) (eulerSlab I)) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt φ (exp (2 * b 0 t) * flux b φ t) t ∧ HasDerivAt (flux b φ) (-(exp (2 * b 0 t) * φ t)) t := by
  obtain ⟨h1, h2, -⟩ := diff_field hI hb hφ ht
  refine ⟨h1.hasDerivAt.congr_deriv ?_, h2.hasDerivAt.congr_deriv ((maxwell_iff hI hb hφ).1 h t ht)⟩
  rw [flux, mul_div_cancel₀ _ (Real.exp_ne_zero _)]

/-- **The strength of the field never changes**, whatever the universe does. -/
theorem strength_kept (hc : IsPreconnected I) (h : IsYangMillsOn (mixmasterMetric b) (alongSide φ) (eulerSlab I)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : φ s ^ 2 + flux b φ s ^ 2 = φ t ^ 2 + flux b φ t ^ 2 := by
  have d : ∀ r ∈ I, HasDerivAt (fun t => φ t ^ 2 + flux b φ t ^ 2) 0 r := fun r hr => by
    obtain ⟨h1, h2⟩ := field_turns hI hb hφ h hr
    exact ((h1.fun_pow 2).fun_add (h2.fun_pow 2)).congr_deriv (by push_cast; ring)
  exact hI.is_const_of_deriv_eq_zero hc (fun r hr => (d r hr).differentiableAt.differentiableWithinAt) (fun r hr => (d r hr).deriv) hs ht

end maxwell

/-! ## 4. Einstein's equations with the field -/

/-- What the field pushes with: `X (φ² + π²)/(2e²)`. -/
def load (e : ℝ) (b : Fin 3 → ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := exp (2 * b 0 t) * (φ t ^ 2 + flux b φ t ^ 2) / (2 * e ^ 2)

/-- In along its own side, out along the other two. -/
def side : Fin 3 → ℝ := ![-1, 1, 1]

theorem lw_gw {e : ℝ} (he : e ≠ 0) (b : Fin 3 → ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    lw e (gw b t) (deriv φ t) (φ t) 0 = load e b φ t ∧ ∀ i : Fin 3, lw e (gw b t) (deriv φ t) (φ t) i.succ = side i * load e b φ t / exp (2 * ∑ k, b k t) * gw b t i.succ := by
  obtain ⟨g0, g1, g2, g3⟩ := gw_zero b t
  have h0 := Real.exp_ne_zero (2 * b 0 t)
  have h1 := Real.exp_ne_zero (2 * b 1 t)
  have h2 := Real.exp_ne_zero (2 * b 2 t)
  have hS : ∑ c, sq (gw b t) (deriv φ t) (φ t) c / gw b t c = 2 * (φ t ^ 2 / (exp (2 * b 1 t) * exp (2 * b 2 t)) - deriv φ t ^ 2 / (exp (2 * b 0 t) ^ 2 * exp (2 * b 1 t) * exp (2 * b 2 t))) := by
    rw [Fin.sum_univ_four]
    simp only [sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, g0, g1, g2, g3]
    field_simp; ring
  have hZ := exp_two_sum fun k => b k t
  refine ⟨?_, fun i => ?_⟩
  · rw [lw, hS, g0, load, flux]
    simp only [sq, Matrix.cons_val_zero, g1]
    field_simp; ring
  · rw [lw, hS, load, flux, hZ]
    fin_cases i
    · simp only [Fin.zero_eta, show (Fin.succ 0 : Fin 4) = 1 from rfl, sq, side, Matrix.cons_val_zero, Matrix.cons_val_one, g0, g1]
      field_simp; ring
    · simp only [Fin.mk_one, show (Fin.succ 1 : Fin 4) = 2 from rfl, sq, side, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, g2, g3]
      field_simp; ring
    · simp only [Fin.reduceFinMk, show (Fin.succ 2 : Fin 4) = 3 from rfl, sq, side, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, g2, g3]
      field_simp; ring

theorem solve_three {r y₀ y₁ y₂ d f K₀ K₁ K₂ L M : ℝ} (hr : r = -d - (y₀ + y₁ + y₂) - f) :
    (r + 1 / 2 * (-r + (y₀ + y₁ + y₂)) - L = M ∧ y₀ - 1 / 2 * (-r + (y₀ + y₁ + y₂)) + L = K₀ ∧ y₁ - 1 / 2 * (-r + (y₀ + y₁ + y₂)) + L = K₁ ∧ y₂ - 1 / 2 * (-r + (y₀ + y₁ + y₂)) + L = K₂) ↔
      (d + f + 2 * (M + L) = 0 ∧ y₀ = K₀ + L + (M - (K₀ + K₁ + K₂)) / 2 ∧ y₁ = K₁ + L + (M - (K₀ + K₁ + K₂)) / 2 ∧ y₂ = K₂ + L + (M - (K₀ + K₁ + K₂)) / 2) := by
  constructor <;> rintro ⟨h, h0, h1, h2⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Einstein's equations of the closed universe with the field, a fluid and `Λ`**: the field pulls its own side in and pushes the other two out. -/
theorem einstein_light_iff {b : Fin 3 → ℝ → ℝ} {φ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) (hφ : ContDiffOn ℝ 2 φ I) {e : ℝ} (he : e ≠ 0) (κ Λ : ℝ) (ρ P : ℝ → ℝ) :
    EinsteinEquation (mixmasterMetric b) Λ κ (fun p => gaugeStress e (mixmasterMetric b) (alongSide φ) p + fluid b ρ P p) (eulerSlab I) ↔ ∀ t ∈ I,
      dewitt (fun i => deriv (b i) t) + wallPot (fun k => b k t) + 2 * exp (2 * ∑ k, b k t) * (κ * ρ t + Λ) + 2 * κ * load e b φ t = 0 ∧
        ∀ i, deriv (deriv (b i)) t = wallForce (fun k => b k t) i + push κ Λ (ρ t) (P t) (fun k => b k t) + κ * (side i * load e b φ t) := by
  rw [← forall_eulerSlab]
  refine forall₂_congr fun x hx => ?_
  have hn := hI.mem_nhds hx.1
  have hc : ∀ i, ContDiffAt ℝ 2 (b i) (x 0) := fun i => (hb i).contDiffAt hn
  have hNc : ContDiffAt ℝ 2 (fun t => exp (∑ i, b i t)) (x 0) := (ContDiffAt.sum fun i _ => hc i).exp
  have hr : ∀ k j, ricci (mixmasterMetric b) k j x = fr (ricFrame (fun t => exp (∑ i, b i t)) b (x 0)) x k j := fun k j => by
    rw [fr_apply, mixmasterMetric, ricci_bianchiNine hNc (Real.exp_ne_zero _) hx.2 hc]
  have hT : ∀ k j, (gaugeStress e (mixmasterMetric b) (alongSide φ) x + fluid b ρ P x) k j = fr (fun a => lw e (gw b (x 0)) (deriv φ (x 0)) (φ (x 0)) a + tw b ρ P (x 0) a) x k j := fun k j => by
    rw [Matrix.add_apply, stress_along hx.2 (gw_ne b _) (metric_fr b x) ((hφ.contDiffAt hn).differentiableAt (by norm_num)), fluid_fr, fr_apply, fr_apply, fr_apply, ← Finset.sum_add_distrib]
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
  obtain ⟨l0, l⟩ := lw_gw he b φ (x 0)
  have l1 := l 0
  have l2 := l 1
  have l3 := l 2
  rw [show (Fin.succ 0 : Fin 4) = 1 from rfl] at l1
  rw [show (Fin.succ 1 : Fin 4) = 2 from rfl] at l2
  rw [show (Fin.succ 2 : Fin 4) = 3 from rfl] at l3
  rw [Fin.forall_fin_succ, all_three, all_three]
  simp only [show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl, l0, l1, l2, l3, Fin.sum_univ_four, r1, r2, r3, rs]
  simp only [gw, tw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have key := solve_three (r := ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 0) (y₀ := deriv (deriv (b 0)) (x 0) - wallForce (fun k => b k (x 0)) 0) (y₁ := deriv (deriv (b 1)) (x 0) - wallForce (fun k => b k (x 0)) 1)
    (y₂ := deriv (deriv (b 2)) (x 0) - wallForce (fun k => b k (x 0)) 2) (d := dewitt fun i => deriv (b i) (x 0)) (f := wallPot fun k => b k (x 0))
    (K₀ := κ * (P (x 0) * exp (2 * ∑ k, b k (x 0)) + side 0 * load e b φ (x 0))) (K₁ := κ * (P (x 0) * exp (2 * ∑ k, b k (x 0)) + side 1 * load e b φ (x 0))) (K₂ := κ * (P (x 0) * exp (2 * ∑ k, b k (x 0)) + side 2 * load e b φ (x 0)))
    (L := Λ * exp (2 * ∑ k, b k (x 0))) (M := κ * (load e b φ (x 0) + ρ (x 0) * exp (2 * ∑ k, b k (x 0)))) (by rw [r0, ← sum_force]; simp only [Fin.sum_univ_three]; ring)
  have h0 := Real.exp_ne_zero (2 * b 0 (x 0))
  have h1 := Real.exp_ne_zero (2 * b 1 (x 0))
  have h2 := Real.exp_ne_zero (2 * b 2 (x 0))
  have s0 : side 0 = -1 := rfl
  have s1 : side 1 = 1 := rfl
  have s2 : side 2 = 1 := rfl
  simp only [s0, s1, s2] at key ⊢
  simp only [push]
  generalize load e b φ (x 0) = u at *
  generalize ricFrame (fun t => exp (∑ i, b i t)) b (x 0) 0 = r at *
  generalize exp (2 * ∑ k, b k (x 0)) = Z at *
  generalize exp (2 * b 0 (x 0)) = X at *
  generalize exp (2 * b 1 (x 0)) = Y at *
  generalize exp (2 * b 2 (x 0)) = W at *
  have tr : ∀ u v w : ℝ, r / -Z + X / Z * u / X + Y / Z * v / Y + W / Z * w / W = (-r + (u + v + w)) / Z := fun u v w => by field_simp; ring
  simp only [tr]
  have sd : ∀ {V : ℝ}, V ≠ 0 → ∀ y s σ : ℝ, (V / Z * y - 1 / 2 * (s / Z) * V + Λ * V = κ * (σ * u / Z * V + P (x 0) * V) ↔ y - 1 / 2 * s + Λ * Z = κ * (P (x 0) * Z + σ * u)) := fun {V} hV y s σ => by
    constructor <;> intro h
    · field_simp at h; linear_combination h / 2
    · field_simp; linear_combination 2 * h
  have top : ∀ s, (r - 1 / 2 * (s / Z) * -Z + Λ * -Z = κ * (u + ρ (x 0) * Z) ↔ r + 1 / 2 * s - Λ * Z = κ * (u + ρ (x 0) * Z)) := fun s => by
    have e : 1 / 2 * (s / Z) * -Z = -(1 / 2 * s) := by field_simp
    rw [e]; constructor <;> intro h <;> linarith
  rw [sd h0, sd h1, sd h2, top, key]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;> constructor <;> intro h <;> linear_combination h

/-! ## 5. The flow with the field -/

/-- The weights of the universe at rest. -/
def sw (c : Fin 3 → ℝ) : Fin 4 → ℝ := ![-1, exp (2 * c 0), exp (2 * c 1), exp (2 * c 2)]

theorem sw_ne (c : Fin 3 → ℝ) (a : Fin 4) : sw c a ≠ 0 := by fin_cases a <;> simp [sw, Real.exp_ne_zero]

theorem still_fr (c : Fin 3 → ℝ) (x : Coord 4) : still c x = fr (sw c) x := by
  ext k j
  rw [still_apply, fr_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl, sw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem lw_still {e : ℝ} (he : e ≠ 0) (c : Fin 3 → ℝ) (f : ℝ) (i : Fin 3) :
    lw e (sw c) 0 f i.succ = exp (2 * c i) * (side i * (exp (2 * c 0) * f ^ 2 / (2 * e ^ 2)) / exp (2 * ∑ k, c k)) := by
  have h0 := Real.exp_ne_zero (2 * c 0)
  have h1 := Real.exp_ne_zero (2 * c 1)
  have h2 := Real.exp_ne_zero (2 * c 2)
  have hS : ∑ a, sq (sw c) 0 f a / sw c a = 2 * f ^ 2 / (exp (2 * c 1) * exp (2 * c 2)) := by
    rw [Fin.sum_univ_four]
    simp only [sq, sw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; ring
  rw [lw, hS, exp_two_sum]
  fin_cases i
  · simp only [Fin.zero_eta, show (Fin.succ 0 : Fin 4) = 1 from rfl, sq, sw, side, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  · simp only [Fin.mk_one, show (Fin.succ 1 : Fin 4) = 2 from rfl, sq, sw, side, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; ring
  · simp only [Fin.reduceFinMk, show (Fin.succ 2 : Fin 4) = 3 from rfl, sq, sw, side, Matrix.cons_val]
    field_simp; ring

/-- The stress of the field on space at rest, without its part along the time. -/
theorem stress_still {e : ℝ} (he : e ≠ 0) (c : Fin 3 → ℝ) (f : ℝ) {x : Coord 4} (hs : sin (x 1) ≠ 0) (k j : Fin 4) :
    gaugeStress e (still c) (alongSide fun _ => f) x k j - gaugeStress e (still c) (alongSide fun _ => f) x 0 0 * (coframe x 0 k * coframe x 0 j) =
      ∑ i : Fin 3, coframe x i.succ k * coframe x i.succ j * (exp (2 * c i) * (side i * (exp (2 * c 0) * f ^ 2 / (2 * e ^ 2)) / exp (2 * ∑ k, c k))) := by
  have h := fun μ ν => stress_along (φ := fun _ => f) hs (sw_ne c) (still_fr c x) (differentiableAt_const f) e μ ν
  simp only [deriv_const'] at h
  have h00 : fr (lw e (sw c) 0 f) x 0 0 = lw e (sw c) 0 f 0 := by rw [fr_apply, Fin.sum_univ_four]; simp [coframe]
  rw [h, h, h00, fr_apply, Fin.sum_univ_succ]
  simp only [lw_still he]
  ring

/-- **The flow of space with the field, a fluid and `Λ`**: the force of Einstein's equations as a velocity. Space at rest has the magnetic part of the field alone. -/
theorem flow_light_iff {c : ℝ → Fin 3 → ℝ} {s κ Λ ρ P e f : ℝ} (he : e ≠ 0) :
    (∀ x : Coord 4, sin (x 1) ≠ 0 → ∀ k j, HasDerivAt (fun s => still (c s) x k j)
      (-2 * (exp (2 * ∑ k, c s k) * (ricci (still (c s)) k j x - (κ * (ρ - P) / 2 + Λ) * (still (c s) x k j + coframe x 0 k * coframe x 0 j) -
        κ * (gaugeStress e (still (c s)) (alongSide fun _ => f) x k j - gaugeStress e (still (c s)) (alongSide fun _ => f) x 0 0 * (coframe x 0 k * coframe x 0 j))))) s) ↔
      ∀ i, HasDerivAt (fun s => c s i) (wallForce (c s) i + push κ Λ ρ P (c s) + κ * (side i * (exp (2 * c s 0) * f ^ 2 / (2 * e ^ 2)))) s := by
  rw [← still_deriv_iff]
  refine forall₂_congr fun x hx => forall₂_congr fun k j => ?_
  have a : ∀ u v : ℝ, -u + v + u = v := fun u v => by ring
  have hZ := Real.exp_ne_zero (2 * ∑ k, c s k)
  have q : ∀ i, exp (2 * ∑ k, c s k) * ricSide (c s) i = -wallForce (c s) i := fun i => by rw [ricSide]; field_simp
  have q' : ∀ v : ℝ, exp (2 * ∑ k, c s k) * (v / exp (2 * ∑ k, c s k)) = v := fun v => by field_simp
  rw [stress_still he _ _ hx, ricci_still hx, still_apply, a]
  have e1 : ∀ S₁ S₂ S₃ : Fin 3 → ℝ, -2 * (exp (2 * ∑ k, c s k) * (∑ i, S₁ i - (κ * (ρ - P) / 2 + Λ) * ∑ i, S₂ i - κ * ∑ i, S₃ i)) = ∑ i, -2 * (exp (2 * ∑ k, c s k) * (S₁ i - (κ * (ρ - P) / 2 + Λ) * S₂ i - κ * S₃ i)) := fun S₁ S₂ S₃ => by
    generalize exp (2 * ∑ k, c s k) = Z
    simp only [Fin.sum_univ_three]; ring
  rw [e1]
  have e2 : ∀ i : Fin 3, -2 * (exp (2 * ∑ k, c s k) * (coframe x i.succ k * coframe x i.succ j * (exp (2 * c s i) * ricSide (c s) i) - (κ * (ρ - P) / 2 + Λ) * (coframe x i.succ k * coframe x i.succ j * exp (2 * c s i)) -
      κ * (coframe x i.succ k * coframe x i.succ j * (exp (2 * c s i) * (side i * (exp (2 * c s 0) * f ^ 2 / (2 * e ^ 2)) / exp (2 * ∑ k, c s k)))))) =
      coframe x i.succ k * coframe x i.succ j * (exp (2 * c s i) * (2 * (wallForce (c s) i + push κ Λ ρ P (c s) + κ * (side i * (exp (2 * c s 0) * f ^ 2 / (2 * e ^ 2)))))) := fun i => by
    have q1 := q i
    have q2 := q' (side i * (exp (2 * c s 0) * f ^ 2 / (2 * e ^ 2)))
    rw [push]
    generalize side i * (exp (2 * c s 0) * f ^ 2 / (2 * e ^ 2)) = v at *
    generalize v / exp (2 * ∑ k, c s k) = v' at *
    linear_combination (-2 * (coframe x i.succ k * coframe x i.succ j * exp (2 * c s i))) * q1 + (2 * κ * (coframe x i.succ k * coframe x i.succ j * exp (2 * c s i))) * q2
  rw [Finset.sum_congr rfl fun i _ => e2 i]

/-- The divergence of the field with its index lowered: the right side of the field's own flow, `∂A = D F`. -/
def current (g : MetricField 4) (A : Triplet) (i : Fin 3) (j : Fin 4) (p : Coord 4) : ℝ := (√|(g p).det|)⁻¹ * ∑ ν, g p j ν * ∑ μ, coordPartial μ (raised g A i μ ν) p

/-- On space at rest it is `−X²/e^{2Σc}` times the potential. -/
theorem current_still (c : Fin 3 → ℝ) (f : ℝ) {x : Coord 4} (hs : sin (x 1) ≠ 0) (j : Fin 4) : current (still c) (alongSide fun _ => f) 0 j x = -(exp (2 * c 0) ^ 2 / exp (2 * ∑ k, c k) * f) * coframe x 1 j := by
  have p0 := Real.exp_pos (2 * c 0)
  have p1 := Real.exp_pos (2 * c 1)
  have p2 := Real.exp_pos (2 * c 2)
  obtain ⟨R, hR⟩ : ∃ R, R = √|sw c 0 * sw c 1 * sw c 2 * sw c 3| := ⟨_, rfl⟩
  have hR0 : R ≠ 0 := by
    rw [hR]; refine (Real.sqrt_pos.2 (abs_pos.2 ?_)).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sw_ne c 0) (sw_ne c 1)) (sw_ne c 2)) (sw_ne c 3)
  have hr : ∀ μ ν : Fin 4, raised (still c) (alongSide fun _ => f) 0 μ ν =ᶠ[𝓝 x] fun q => |sin (x 1)| / sin (x 1) * tab (fun _ => 0) (fun _ => R * (f / (sw c 2 * sw c 3))) μ ν q := fun μ ν => by
    filter_upwards [sign_near hs] with q hq
    rw [raised_along (φ := fun _ => f) hq.1 (sw_ne c) (still_fr c q) (differentiableAt_const f), if_pos rfl, ← hR, ← hq.2, mul_assoc, box_mul, deriv_const, zero_div, mul_zero, tab_eq _ _ hq.1]
    have := hq.1
    field_simp
  have hd : ∀ ν, ∑ μ, coordPartial μ (raised (still c) (alongSide fun _ => f) 0 μ ν) x = |sin (x 1)| * (-(R * (f / (sw c 2 * sw c 3)))) * frameVec x ν 1 := fun ν => by
    have d := div_tab (P := fun _ => 0) (B := fun _ => R * (f / (sw c 2 * sw c 3))) (x := x) (differentiableAt_const _) (differentiableAt_const _) ν
    have e : ∀ μ, coordPartial μ (raised (still c) (alongSide fun _ => f) 0 μ ν) x = |sin (x 1)| / sin (x 1) * coordPartial μ (tab (fun _ => 0) (fun _ => R * (f / (sw c 2 * sw c 3))) μ ν) x := fun μ => by rw [coordPartial_congr (hr μ ν)]; exact coordPartial_const_mul _ _ _ _
    have v : (![0, sin (x 1) * cos (x 3), sin (x 3), -(cos (x 1) * sin (x 3))] : Fin 4 → ℝ) ν = sin (x 1) * frameVec x ν 1 := by
      fin_cases ν <;> simp [frameVec] <;> field_simp
    rw [Finset.sum_congr rfl fun μ _ => e μ, ← Finset.mul_sum, d, v, deriv_const]
    field_simp; ring
  have hE : ∀ a, ∑ ν, coframe x a ν * frameVec x ν 1 = if a = 1 then 1 else 0 := fun a => by rw [← Matrix.mul_apply, coframe_mul_frameVec hs, Matrix.one_apply]
  have hg : ∑ ν, still c x j ν * frameVec x ν 1 = exp (2 * c 0) * coframe x 1 j := by
    have e : ∑ ν, still c x j ν * frameVec x ν 1 = ∑ a, coframe x a j * sw c a * ∑ ν, coframe x a ν * frameVec x ν 1 := by
      simp only [still_fr, fr_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]; simp only [hE, Fin.sum_univ_four]; simp [sw]; ring
  have hdet : √|(still c x).det| = |sin (x 1)| * R := by rw [still_fr, det_fr, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_pow, Real.sqrt_sq (abs_nonneg _), hR]
  have hsum : ∑ ν, still c x j ν * ∑ μ, coordPartial μ (raised (still c) (alongSide fun _ => f) 0 μ ν) x = |sin (x 1)| * (-(R * (f / (sw c 2 * sw c 3)))) * (exp (2 * c 0) * coframe x 1 j) := by
    rw [← hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by rw [hd]; ring
  have ha := abs_ne_zero.2 hs
  have h2 : sw c 2 = exp (2 * c 1) := rfl
  have h3 : sw c 3 = exp (2 * c 2) := rfl
  rw [current, hsum, hdet, exp_two_sum, h2, h3]
  field_simp

/-- **The field's own flow** `∂A = D F` on space at rest, at the speed `e^{2Σb}` of the flow of space, is `φ' = −X² φ`: it fades at the square of the rate at which it turns in gravity (`field_turns`). -/
theorem field_flow_iff {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} {s : ℝ} :
    (∀ x : Coord 4, sin (x 1) ≠ 0 → ∀ j, HasDerivAt (fun s => alongSide (fun _ => φ s) 0 j x) (exp (2 * ∑ k, c s k) * current (still (c s)) (alongSide fun _ => φ s) 0 j x) s) ↔ HasDerivAt φ (-(exp (2 * c s 0) ^ 2 * φ s)) s := by
  have hA : ∀ (x : Coord 4) (j : Fin 4), (fun s => alongSide (fun _ => φ s) 0 j x) = fun s => φ s * coframe x 1 j := fun x j => by funext s; simp [alongSide]
  have hv : ∀ x : Coord 4, sin (x 1) ≠ 0 → ∀ j, exp (2 * ∑ k, c s k) * current (still (c s)) (alongSide fun _ => φ s) 0 j x = -(exp (2 * c s 0) ^ 2 * φ s) * coframe x 1 j := fun x hx j => by
    have hZ := Real.exp_ne_zero (2 * ∑ k, c s k)
    rw [current_still _ _ hx]; field_simp
  constructor
  · intro h
    have hs : sin (eastPt 1) ≠ 0 := by simp [eastPt]
    have h1 := h eastPt hs 1
    rw [hA, hv _ hs] at h1
    have e : coframe eastPt 1 1 = 1 := by simp [coframe, eastPt]
    simpa [e] using h1
  · intro h x hx j
    rw [hA, hv x hx]
    exact h.mul_const _

end RH.MatterFlow

end

#print axioms RH.MatterFlow.strength_along
#print axioms RH.MatterFlow.stress_along
#print axioms RH.MatterFlow.div_tab
#print axioms RH.MatterFlow.raised_along
#print axioms RH.MatterFlow.maxwell_iff
#print axioms RH.MatterFlow.field_turns
#print axioms RH.MatterFlow.strength_kept
#print axioms RH.MatterFlow.einstein_light_iff
#print axioms RH.MatterFlow.flow_light_iff
#print axioms RH.MatterFlow.current_still
#print axioms RH.MatterFlow.field_flow_iff
