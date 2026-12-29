import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkIntegrate

/-!
# A ring of closed cubes round a loop: light cannot see it, and it never softens the loop

Tom, 2026-12-29: "Close the cubes"; "the step that are negative what special about them"; "yeah lets dig into it".

A loop of four links is held. Three copies of it are set round it in a ring, with walls between neighbouring copies, and at each of the four corners the ring is filled by a square. That is four closed cubes and sixteen walls and no sheet parallel to the loop: no closed surface carries the turn of the loop.

`G` is any compact group with its Haar measure `μ`, `w` any continuous weight `≥ 0` with `w(g h g⁻¹) = w(h)` and `w(g⁻¹) = w(g)`.

* `col b x y`: one side of the loop, the holonomy `b` on the held copy, the three copies of it free, between the rungs `x` and `y` of its two corners.
* `ringZ b`: the ring over the loop `b 0, b 1, b 2, b 3`, every rung and every copy free.
* **`ring_light`**: where all turns commute the ring does not depend on the loop at all.
* **`ring_le`**: in any `G` the ring is largest when the loop does not turn: `ringZ b ≤ ringZ 1`. Cut the net through two opposite corners. The two halves are mirror images up to the loop, and the square of their sum decides (`ab ≤ (a² + b²)/2`); a gauge transformation undoes a half against its own mirror.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FractalFabric

open MeasureTheory Function

/-! ## A closed chain of four, cut in two -/

section chain

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- An integral after a map that keeps the measure. -/
theorem int_pres' {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {φ : Θ → Θ} (h : MeasurePreserving φ ν ν) {F : Θ → ℝ} (hF : AEStronglyMeasurable F ν) : ∫ x, F (φ x) ∂ν = ∫ x, F x ∂ν := by
  have e := integral_map (μ := ν) h.measurable.aemeasurable (f := F) (by rw [h.map_eq]; exact hF)
  rw [h.map_eq] at e; exact e.symm

/-- Moving the first of four. -/
theorem first_moved {φ : Ω → Ω} (h : MeasurePreserving φ ν ν) : MeasurePreserving (fun (c : Fin 4 → Ω) i => if i = 0 then φ (c i) else c i) (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) :=
  measurePreserving_pi (fun _ : Fin 4 => ν) (fun _ : Fin 4 => ν) (f := fun i u => if i = 0 then φ u else u) fun i => by
    by_cases hi : i = 0
    · simp only [hi, if_true]; exact h
    · simp only [hi, if_false]; exact MeasurePreserving.id ν

theorem intΩ {F : (Fin 4 → Ω) → ℝ} (hF : Continuous F) : Integrable F (Measure.pi fun _ : Fin 4 => ν) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The chain through a free middle. -/
def through (q : Ω → ℝ) (A B : Ω → Ω → ℝ) (x y : Ω) : ℝ := ∫ z, q z * (A x z * B z y) ∂ν

theorem cont_through {q : Ω → ℝ} {A B : Ω → Ω → ℝ} (hq : Continuous q) (hA : Continuous (uncurry A)) (hB : Continuous (uncurry B)) : Continuous (uncurry (through ν q A B)) := by
  have h : Continuous (uncurry fun (p : Ω × Ω) (z : Ω) => q z * (A p.1 z * B z p.2)) :=
    (hq.comp continuous_snd).mul ((hA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul (hB.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  have h2 := continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ
  simp only [Measure.restrict_univ] at h2
  exact h2

/-- **The chain, cut at two opposite places.** -/
theorem chain_cut {q : Ω → ℝ} {A B C D : Ω → Ω → ℝ} (hq : Continuous q) (hA : Continuous (uncurry A)) (hB : Continuous (uncurry B)) (hC : Continuous (uncurry C)) (hD : Continuous (uncurry D)) :
    ∫ c : Fin 4 → Ω, q (c 0) * q (c 1) * q (c 2) * q (c 3) * (A (c 0) (c 1) * B (c 1) (c 2) * C (c 2) (c 3) * D (c 3) (c 0)) ∂(Measure.pi fun _ => ν) =
      ∫ c : Fin 4 → Ω, q (c 0) * q (c 2) * (through ν q A B (c 0) (c 2) * through ν q C D (c 2) (c 0)) ∂(Measure.pi fun _ => ν) := by
  have two : ∀ {K : Ω → Ω → ℝ}, Continuous (uncurry K) → ∀ i j : Fin 4, Continuous fun c : Fin 4 → Ω => K (c i) (c j) := fun hK i j => hK.comp (show Continuous fun c : Fin 4 → Ω => (c i, c j) from (continuous_apply i).prodMk (continuous_apply j))
  have one : ∀ i : Fin 4, Continuous fun c : Fin 4 → Ω => q (c i) := fun i => hq.comp (continuous_apply i)
  have c1 : Continuous fun c : Fin 4 → Ω => q (c 0) * q (c 1) * q (c 2) * q (c 3) * (A (c 0) (c 1) * B (c 1) (c 2) * C (c 2) (c 3) * D (c 3) (c 0)) :=
    ((((one 0).mul (one 1)).mul (one 2)).mul (one 3)).mul ((((two hA 0 1).mul (two hB 1 2)).mul (two hC 2 3)).mul (two hD 3 0))
  rw [YMIRBasin.ConcreteLink.integral_pi_update (fun _ : Fin 4 => ν) _ (intΩ ν c1) 1]
  have e1 : ∀ c : Fin 4 → Ω, ∫ z, q (update c 1 z 0) * q (update c 1 z 1) * q (update c 1 z 2) * q (update c 1 z 3) * (A (update c 1 z 0) (update c 1 z 1) * B (update c 1 z 1) (update c 1 z 2) * C (update c 1 z 2) (update c 1 z 3) * D (update c 1 z 3) (update c 1 z 0)) ∂ν =
      q (c 0) * q (c 2) * q (c 3) * (through ν q A B (c 0) (c 2) * (C (c 2) (c 3) * D (c 3) (c 0))) := fun c => by
    unfold through
    rw [← integral_mul_const, ← integral_const_mul]
    congr 1; funext z
    simp only [update_self, ne_eq, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide, not_false_eq_true, update_of_ne]
    ring
  simp only [e1]
  have hT := cont_through ν hq hA hB
  have c2 : Continuous fun c : Fin 4 → Ω => q (c 0) * q (c 2) * q (c 3) * (through ν q A B (c 0) (c 2) * (C (c 2) (c 3) * D (c 3) (c 0))) :=
    (((one 0).mul (one 2)).mul (one 3)).mul ((two hT 0 2).mul ((two hC 2 3).mul (two hD 3 0)))
  rw [YMIRBasin.ConcreteLink.integral_pi_update (fun _ : Fin 4 => ν) _ (intΩ ν c2) 3]
  congr 1; funext c
  conv_rhs => rw [through.eq_def ν q C D, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext z
  simp only [update_self, ne_eq, show (0 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide, not_false_eq_true, update_of_ne]
  ring

/-- The square of a half after the first corner is moved. -/
theorem moved_square {q : Ω → ℝ} (hq : Continuous q) {F H : Ω → Ω → ℝ} (hF : Continuous (uncurry F)) {φ : Ω → Ω} (hφ : MeasurePreserving φ ν ν) (hqφ : ∀ x, q (φ x) = q x) (h : ∀ x y, F (φ x) y = H x y) :
    ∫ c : Fin 4 → Ω, q (c 0) * q (c 2) * F (c 0) (c 2) ^ 2 ∂(Measure.pi fun _ => ν) = ∫ c : Fin 4 → Ω, q (c 0) * q (c 2) * H (c 0) (c 2) ^ 2 ∂(Measure.pi fun _ => ν) := by
  have hc : Continuous fun c : Fin 4 → Ω => q (c 0) * q (c 2) * F (c 0) (c 2) ^ 2 :=
    ((hq.comp (continuous_apply 0)).mul (hq.comp (continuous_apply 2))).mul ((hF.comp (show Continuous fun c : Fin 4 → Ω => (c 0, c 2) from (continuous_apply 0).prodMk (continuous_apply 2))).pow 2)
  rw [← int_pres' (first_moved ν hφ) hc.aestronglyMeasurable]
  congr 1; funext c
  have h0 : (if (0 : Fin 4) = 0 then φ (c 0) else c 0) = φ (c 0) := if_pos rfl
  have h2 : (if (2 : Fin 4) = 0 then φ (c 2) else c 2) = c 2 := if_neg (by decide)
  show q (if (0 : Fin 4) = 0 then φ (c 0) else c 0) * q (if (2 : Fin 4) = 0 then φ (c 2) else c 2) * F (if (0 : Fin 4) = 0 then φ (c 0) else c 0) (if (2 : Fin 4) = 0 then φ (c 2) else c 2) ^ 2 = _
  rw [h0, h2, hqφ, h]

/-- **The mirror**: a product of two halves is at most the mean of their squares. -/
theorem mirror {q : Ω → ℝ} (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x) {F H : Ω → Ω → ℝ} (hF : Continuous (uncurry F)) (hH : Continuous (uncurry H)) :
    ∫ c : Fin 4 → Ω, q (c 0) * q (c 2) * (F (c 0) (c 2) * H (c 0) (c 2)) ∂(Measure.pi fun _ => ν) ≤
      ((∫ c : Fin 4 → Ω, q (c 0) * q (c 2) * F (c 0) (c 2) ^ 2 ∂(Measure.pi fun _ => ν)) + ∫ c : Fin 4 → Ω, q (c 0) * q (c 2) * H (c 0) (c 2) ^ 2 ∂(Measure.pi fun _ => ν)) / 2 := by
  have two : ∀ {K : Ω → Ω → ℝ}, Continuous (uncurry K) → Continuous fun c : Fin 4 → Ω => K (c 0) (c 2) := fun hK => hK.comp (show Continuous fun c : Fin 4 → Ω => (c 0, c 2) from (continuous_apply 0).prodMk (continuous_apply 2))
  have cq : Continuous fun c : Fin 4 → Ω => q (c 0) * q (c 2) := (hq.comp (continuous_apply 0)).mul (hq.comp (continuous_apply 2))
  have i1 : Integrable (fun c : Fin 4 → Ω => q (c 0) * q (c 2) * F (c 0) (c 2) ^ 2) (Measure.pi fun _ : Fin 4 => ν) := intΩ ν (cq.mul ((two hF).pow 2))
  have i2 : Integrable (fun c : Fin 4 → Ω => q (c 0) * q (c 2) * H (c 0) (c 2) ^ 2) (Measure.pi fun _ : Fin 4 => ν) := intΩ ν (cq.mul ((two hH).pow 2))
  rw [← integral_add i1 i2, ← integral_div]
  refine integral_mono (intΩ ν (cq.mul ((two hF).mul (two hH)))) ((i1.add i2).div_const 2) fun c => ?_
  show q (c 0) * q (c 2) * (F (c 0) (c 2) * H (c 0) (c 2)) ≤ (q (c 0) * q (c 2) * F (c 0) (c 2) ^ 2 + q (c 0) * q (c 2) * H (c 0) (c 2) ^ 2) / 2
  nlinarith [mul_nonneg (mul_nonneg (hq0 (c 0)) (hq0 (c 2))) (sq_nonneg (F (c 0) (c 2) - H (c 0) (c 2)))]

end chain

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A weight of a face. -/
structure FaceW (G : Type*) [Group G] [TopologicalSpace G] where
  w : G → ℝ
  cont : Continuous w
  nonneg : ∀ g, 0 ≤ w g
  conj : ∀ g h, w (g * h * g⁻¹) = w h
  inv : ∀ g, w g⁻¹ = w g

theorem FaceW.comm (w : FaceW G) (a b : G) : w.w (a * b) = w.w (b * a) := by
  rw [← w.conj a (b * a)]; congr 1; group

variable (μ : Measure G) [IsProbabilityMeasure μ] (w : FaceW G)

/-- The four rungs at a corner. -/
abbrev Rung (G : Type*) : Type _ := Fin 4 → G

/-- The square that fills the ring at a corner. -/
def sq (x : Rung G) : ℝ := w.w (x 0 * x 1 * x 2 * x 3)

/-- The four walls over one side of the loop. -/
def walls (b : G) (x y : Rung G) (a : Fin 3 → G) : ℝ :=
  w.w (b * y 0 * (a 0)⁻¹ * (x 0)⁻¹) * w.w (a 0 * y 1 * (a 1)⁻¹ * (x 1)⁻¹) * w.w (a 1 * y 2 * (a 2)⁻¹ * (x 2)⁻¹) * w.w (a 2 * y 3 * b⁻¹ * (x 3)⁻¹)

/-- One side of the loop, its three copies free. -/
def col (b : G) (x y : Rung G) : ℝ := ∫ a, walls w b x y a ∂(Measure.pi fun _ : Fin 3 => μ)

/-- **The ring of cubes over a loop.** -/
def ringZ (b : Fin 4 → G) : ℝ := ∫ c : Fin 4 → Rung G, sq w (c 0) * sq w (c 1) * sq w (c 2) * sq w (c 3) * (col μ w (b 0) (c 0) (c 1) * col μ w (b 1) (c 1) (c 2) * col μ w (b 2) (c 2) (c 3) * col μ w (b 3) (c 3) (c 0)) ∂(Measure.pi fun _ => Measure.pi fun _ => μ)

/-! ## Continuity -/

theorem cont_sq : Continuous (sq w) := w.cont.comp (by fun_prop)

theorem cont_walls : Continuous fun p : (G × Rung G × Rung G) × (Fin 3 → G) => walls w p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hw := w.cont
  unfold walls
  fun_prop

theorem cont_col : Continuous fun p : G × Rung G × Rung G => col μ w p.1 p.2.1 p.2.2 := by
  have h : Continuous (uncurry fun (p : G × Rung G × Rung G) (a : Fin 3 → G) => walls w p.1 p.2.1 p.2.2 a) := cont_walls w
  simpa [col] using continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : Fin 3 => μ) h isCompact_univ

theorem col_nonneg (b : G) (x y : Rung G) : 0 ≤ col μ w b x y := integral_nonneg fun _ => mul_nonneg (mul_nonneg (mul_nonneg (w.nonneg _) (w.nonneg _)) (w.nonneg _)) (w.nonneg _)

theorem cont_col' {Y : Type*} [TopologicalSpace Y] {f : Y → G} {x y : Y → Rung G} (hf : Continuous f) (hx : Continuous x) (hy : Continuous y) : Continuous fun t => col μ w (f t) (x t) (y t) :=
  (cont_col μ w).comp (hf.prodMk (hx.prodMk hy))

/-! ## A side read backwards, and gauge transformations at a corner -/

/-- **A side read backwards** is the side with the inverse turn. -/
theorem col_back (b : G) (x y : Rung G) (hμ : MeasurePreserving (fun a : Fin 3 → G => fun i => (a i)⁻¹) (Measure.pi fun _ : Fin 3 => μ) (Measure.pi fun _ : Fin 3 => μ)) : col μ w b x y = col μ w b⁻¹ y x := by
  unfold col
  have hc : Continuous fun a : Fin 3 → G => walls w b x y a := (cont_walls w).comp ((continuous_const (y := (b, x, y))).prodMk continuous_id)
  have e := integral_map (μ := Measure.pi fun _ : Fin 3 => μ) hμ.measurable.aemeasurable (f := fun a => walls w b x y a) (by rw [hμ.map_eq]; exact hc.aestronglyMeasurable)
  rw [hμ.map_eq] at e
  rw [e]
  congr 1; funext a
  unfold walls
  have r : ∀ p q r s : G, w.w (p * q * r * s⁻¹) = w.w (p⁻¹ * s * r⁻¹ * q⁻¹) := fun p q r s => by
    rw [← w.inv (p * q * r * s⁻¹), show (p * q * r * s⁻¹)⁻¹ = (s * r⁻¹ * q⁻¹) * p⁻¹ by group, w.comm]
    congr 1; group
  simp only [inv_inv]
  rw [r b (y 0) (a 0) (x 0), r (a 0)⁻¹ (y 1) (a 1) (x 1), r (a 1)⁻¹ (y 2) (a 2) (x 2), r (a 2)⁻¹ (y 3) b⁻¹ (x 3)]
  simp only [inv_inv]

/-- A gauge transformation at the held vertex of a corner. -/
def gg (k : G) (x : Rung G) : Rung G := ![k * x 0, x 1, x 2, x 3 * k⁻¹]

theorem sq_gg (k : G) (x : Rung G) : sq w (gg k x) = sq w x := by
  show w.w (k * x 0 * x 1 * x 2 * (x 3 * k⁻¹)) = w.w (x 0 * x 1 * x 2 * x 3)
  rw [← w.conj k (x 0 * x 1 * x 2 * x 3)]; congr 1; group

theorem col_gg_right (k b : G) (x y : Rung G) : col μ w b x (gg k y) = col μ w (b * k) x y := by
  unfold col
  congr 1; funext a
  show w.w (b * (k * y 0) * (a 0)⁻¹ * (x 0)⁻¹) * _ * _ * w.w (a 2 * (y 3 * k⁻¹) * b⁻¹ * (x 3)⁻¹) = w.w (b * k * y 0 * (a 0)⁻¹ * (x 0)⁻¹) * _ * _ * w.w (a 2 * y 3 * (b * k)⁻¹ * (x 3)⁻¹)
  rw [← mul_assoc b k, mul_inv_rev, ← mul_assoc (a 2) (y 3), ← mul_assoc (a 2 * y 3) k⁻¹]
  rfl

theorem col_gg_left (k b : G) (x y : Rung G) : col μ w b (gg k x) y = col μ w (k⁻¹ * b) x y := by
  unfold col
  congr 1; funext a
  show w.w (b * y 0 * (a 0)⁻¹ * (k * x 0)⁻¹) * _ * _ * w.w (a 2 * y 3 * b⁻¹ * (x 3 * k⁻¹)⁻¹) = w.w (k⁻¹ * b * y 0 * (a 0)⁻¹ * (x 0)⁻¹) * _ * _ * w.w (a 2 * y 3 * (k⁻¹ * b)⁻¹ * (x 3)⁻¹)
  have h1 : w.w (b * y 0 * (a 0)⁻¹ * (k * x 0)⁻¹) = w.w (k⁻¹ * b * y 0 * (a 0)⁻¹ * (x 0)⁻¹) := by
    rw [show b * y 0 * (a 0)⁻¹ * (k * x 0)⁻¹ = (b * y 0 * (a 0)⁻¹ * (x 0)⁻¹) * k⁻¹ by group, w.comm]; congr 1; group
  have h2 : a 2 * y 3 * b⁻¹ * (x 3 * k⁻¹)⁻¹ = a 2 * y 3 * (k⁻¹ * b)⁻¹ * (x 3)⁻¹ := by group
  rw [h1, h2]; rfl

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

theorem gg_preserving (k : G) : MeasurePreserving (gg k) (Measure.pi fun _ : Fin 4 => μ) (Measure.pi fun _ : Fin 4 => μ) := by
  have h : ∀ i : Fin 4, MeasurePreserving ((![fun u => k * u, id, id, fun u => u * k⁻¹] : Fin 4 → G → G) i) μ μ := fun i => by
    fin_cases i
    · exact measurePreserving_mul_left μ k
    · exact MeasurePreserving.id μ
    · exact MeasurePreserving.id μ
    · exact measurePreserving_mul_right μ k⁻¹
  have h2 := measurePreserving_pi (fun _ : Fin 4 => μ) (fun _ : Fin 4 => μ) h
  have e : gg k = fun (a : Fin 4 → G) i => (![fun u => k * u, id, id, fun u => u * k⁻¹] : Fin 4 → G → G) i (a i) := by
    funext x i; fin_cases i <;> rfl
  rw [e]; exact h2

theorem inv_preserving : MeasurePreserving (fun a : Fin 3 → G => fun i => (a i)⁻¹) (Measure.pi fun _ : Fin 3 => μ) (Measure.pi fun _ : Fin 3 => μ) :=
  measurePreserving_pi (fun _ : Fin 3 => μ) (fun _ : Fin 3 => μ) (f := fun _ u => u⁻¹) fun _ => Measure.measurePreserving_inv μ

/-! ## Half of the ring -/

/-- Two sides of the loop, the corner between them free. -/
def half (u v : G) : Rung G → Rung G → ℝ := through (Measure.pi fun _ : Fin 4 => μ) (sq w) (col μ w u) (col μ w v)

theorem cont_col2 (b : G) : Continuous (uncurry (col μ w b)) := cont_col' μ w continuous_const continuous_fst continuous_snd

theorem cont_half (u v : G) : Continuous (uncurry (half μ w u v)) := cont_through _ (cont_sq w) (cont_col2 μ w u) (cont_col2 μ w v)

/-- **Only the product of the two sides is seen.** -/
theorem half_mul (u v : G) (x y : Rung G) : half μ w u v x y = half μ w (u * v) 1 x y := by
  have hc : Continuous fun z : Rung G => sq w z * (col μ w u x z * col μ w v z y) :=
    (cont_sq w).mul ((cont_col' μ w continuous_const continuous_const continuous_id).mul (cont_col' μ w continuous_const continuous_id continuous_const))
  have h := int_pres' (gg_preserving μ v) hc.aestronglyMeasurable
  refine h.symm.trans ?_
  show _ = ∫ z, sq w z * (col μ w (u * v) x z * col μ w 1 z y) ∂(Measure.pi fun _ : Fin 4 => μ)
  congr 1; funext z
  rw [sq_gg, col_gg_right, col_gg_left, inv_mul_cancel]

theorem half_left (k u : G) (x y : Rung G) : half μ w u 1 (gg k x) y = half μ w (k⁻¹ * u) 1 x y := by
  show ∫ z, sq w z * (col μ w u (gg k x) z * col μ w 1 z y) ∂(Measure.pi fun _ : Fin 4 => μ) = ∫ z, sq w z * (col μ w (k⁻¹ * u) x z * col μ w 1 z y) ∂(Measure.pi fun _ : Fin 4 => μ)
  simp only [col_gg_left]

/-- A half against itself, summed over the two corners of the cut. -/
def norm2 (u v : G) : ℝ := ∫ c : Fin 4 → Rung G, sq w (c 0) * sq w (c 2) * half μ w u v (c 0) (c 2) ^ 2 ∂(Measure.pi fun _ => Measure.pi fun _ => μ)

/-- **It does not see the loop.** -/
theorem norm2_one (u v : G) : norm2 μ w u v = norm2 μ w 1 1 := by
  have h1 : ∀ u : G, norm2 μ w u 1 = norm2 μ w 1 1 := fun u =>
    moved_square (Measure.pi fun _ : Fin 4 => μ) (cont_sq w) (cont_half μ w u 1) (gg_preserving μ u) (sq_gg w u) fun x y => by rw [half_left, inv_mul_cancel]
  have h3 : norm2 μ w u v = norm2 μ w (u * v) 1 := by unfold norm2; simp only [half_mul μ w u v]
  rw [h3, h1]

/-- The ring as two halves over the corners `0` and `2`. -/
theorem ring_halves (b : Fin 4 → G) : ringZ μ w b = ∫ c : Fin 4 → Rung G, sq w (c 0) * sq w (c 2) * (half μ w (b 0) (b 1) (c 0) (c 2) * half μ w (b 3)⁻¹ (b 2)⁻¹ (c 0) (c 2)) ∂(Measure.pi fun _ => Measure.pi fun _ => μ) := by
  refine (chain_cut (Measure.pi fun _ : Fin 4 => μ) (cont_sq w) (cont_col2 μ w (b 0)) (cont_col2 μ w (b 1)) (cont_col2 μ w (b 2)) (cont_col2 μ w (b 3))).trans ?_
  congr 1; funext c
  have h : through (Measure.pi fun _ : Fin 4 => μ) (sq w) (col μ w (b 2)) (col μ w (b 3)) (c 2) (c 0) = half μ w (b 3)⁻¹ (b 2)⁻¹ (c 0) (c 2) := by
    show ∫ z, sq w z * (col μ w (b 2) (c 2) z * col μ w (b 3) z (c 0)) ∂(Measure.pi fun _ : Fin 4 => μ) = ∫ z, sq w z * (col μ w (b 3)⁻¹ (c 0) z * col μ w (b 2)⁻¹ z (c 2)) ∂(Measure.pi fun _ : Fin 4 => μ)
    congr 1; funext z
    rw [col_back μ w (b 2) _ _ (inv_preserving μ), col_back μ w (b 3) _ _ (inv_preserving μ), mul_comm (col μ w (b 2)⁻¹ z (c 2))]
  rw [h]; rfl

theorem sq_nonneg' (x : Rung G) : 0 ≤ sq w x := w.nonneg _

/-- The ring over a loop that does not turn. -/
theorem ring_one : ringZ μ w (fun _ => 1) = norm2 μ w 1 1 := by
  rw [ring_halves]
  unfold norm2
  simp only [inv_one, ← pow_two]

/-- **A ring of closed cubes never softens its loop**: in any compact group its partition function is largest where the loop does not turn. -/
theorem ring_le (b : Fin 4 → G) : ringZ μ w b ≤ ringZ μ w fun _ => 1 := by
  rw [ring_halves, ring_one]
  refine (mirror (Measure.pi fun _ : Fin 4 => μ) (cont_sq w) (sq_nonneg' w) (cont_half μ w (b 0) (b 1)) (cont_half μ w (b 3)⁻¹ (b 2)⁻¹)).trans (le_of_eq ?_)
  have h1 := norm2_one μ w (b 0) (b 1)
  have h2 := norm2_one μ w (b 3)⁻¹ (b 2)⁻¹
  unfold norm2 at h1 h2 ⊢
  rw [h1, h2]; ring

/-! ## Light -/

section light

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (w : FaceW A)

/-- Where turns commute, turning the held side is undone by turning its copies. -/
theorem col_light (b : A) (x y : Rung A) : col μ w b x y = col μ w 1 x y := by
  have hp : MeasurePreserving (fun a : Fin 3 → A => fun i => b * a i) (Measure.pi fun _ : Fin 3 => μ) (Measure.pi fun _ : Fin 3 => μ) :=
    measurePreserving_pi (fun _ : Fin 3 => μ) (fun _ : Fin 3 => μ) (f := fun _ u => b * u) fun _ => measurePreserving_mul_left μ b
  have hc : Continuous fun a : Fin 3 → A => walls w b x y a := (cont_walls w).comp ((continuous_const (y := (b, x, y))).prodMk continuous_id)
  refine (int_pres' hp hc.aestronglyMeasurable).symm.trans ?_
  unfold col
  congr 1; funext a
  unfold walls
  have h0 : b * y 0 * (b * a 0)⁻¹ * (x 0)⁻¹ = 1 * y 0 * (a 0)⁻¹ * (x 0)⁻¹ := by rw [mul_inv_rev]; simp [mul_comm, mul_left_comm, mul_assoc]
  have h1 : b * a 0 * y 1 * (b * a 1)⁻¹ * (x 1)⁻¹ = a 0 * y 1 * (a 1)⁻¹ * (x 1)⁻¹ := by rw [mul_inv_rev]; simp [mul_comm, mul_left_comm, mul_assoc]
  have h2 : b * a 1 * y 2 * (b * a 2)⁻¹ * (x 2)⁻¹ = a 1 * y 2 * (a 2)⁻¹ * (x 2)⁻¹ := by rw [mul_inv_rev]; simp [mul_comm, mul_left_comm, mul_assoc]
  have h3 : b * a 2 * y 3 * b⁻¹ * (x 3)⁻¹ = a 2 * y 3 * 1⁻¹ * (x 3)⁻¹ := by rw [inv_one]; simp [mul_comm, mul_left_comm, mul_assoc]
  rw [h0, h1, h2, h3]

/-- **Light does not see the ring**: where turns commute its partition function is the same for every loop. -/
theorem ring_light (b : Fin 4 → A) : ringZ μ w b = ringZ μ w fun _ => 1 := by
  unfold ringZ
  congr 1; funext c
  rw [col_light μ w (b 0), col_light μ w (b 1), col_light μ w (b 2), col_light μ w (b 3)]

end light

end RH.FractalFabric

end

#print axioms RH.FractalFabric.ring_le
#print axioms RH.FractalFabric.ring_light
