import Vendor.Whole.Dec26.DiracTwistor.RotorSpinor
import Vendor.Whole.Dec23.RotorGap.TorusGap
import Vendor.Whole.Dec23.RotorLeeYang.SU2Haar

/-!
# Glued on a sheet and doubled, spinors have the rotors' gap

Tom, 2026-12-26: "if it glued together and doubled then yeah it would".

`RotorSpinor.lean` said that the rotor gap (`RH.RotorGap.rotorGap2D`) does not carry over to spinors. It does, in this sense.

* **Doubled.** `hopf`: a unit spinor `ψ = (α, β)`, which is a rotor with four components, doubled with its conjugate is a rotor with three. `hopf_eq_rotorOf`: for `ψ ∝ (1, Y)` it is
  the direction `rotorOf Y` of the twistor's light. **`dotR_hopf`**: `s · s' = 2 |⟨ψ, ψ'⟩|² − 1`. **`map_hopf`**: the double of a uniform spinor is a uniform rotor.
* **Glued.** `sheetE`: spinors at the sites of a graph, each pair of neighbours with the energy `J (2 |⟨ψ, ψ'⟩|² − 1)`. **`sheetPt_eq`**: on every finite graph the mean of
  `2 |⟨ψ_x, ψ_y⟩|² − 1` is the two-point function of the rotors.
* **`spinor_sheet_gap`**: on the torus `(ℤ/L)²`, at every coupling `β ≥ 0`, that mean falls exponentially with the distance, at a rate that does not depend on `L`.

**What it teaches.** The gluing sees only `|⟨ψ, ψ'⟩|²`, so the phase of each spinor is free at each site. What is left when the phase is free is the double, and the double turns about three
axes that do not commute; that is what the rotor argument needs. The gap of the spinors is the gap of what they double to.

**Triviality check.** That this model of spinors is the model of rotors is known in physics (`CP¹` and `O(3)`); new in the tree. The depth is `rotorGap2D`. `map_hopf` is proved from the
group: the uniform measure does not change under the turns, and every rotor is the double of a spinor.

What is not here: a reason why the light of neighbouring holes, or Dirac's equation, should have this energy: it is put in, not derived; more than two dimensions, where the rotor
gap is not claimed, and the gauge lattice in four, where the open step of Root II is; the continuum limit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Complex MeasureTheory RH.RotorLeeYang RH.RotorGap

/-! ## Isometries from matrices -/

/-- A linear map that keeps the sum of the squares is an isometry of the sphere. -/
theorem exists_iso {n : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (h : ∀ x, ∑ i, T x i ^ 2 = ∑ i, x i ^ 2) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x i, L x i = T (fun j => x j) i := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let g : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        exact h (fun j => x j) }
  exact ⟨g.toLinearIsometryEquiv rfl, fun x i => rfl⟩

/-! ## The double of a spinor -/

/-- A unit spinor `(α, β)` of `ℂ²`, from the four real numbers of a rotor with four components (the first column of `toSU`). -/
def up (s : Rotor 2) : ℂ := ⟨comp 0 s, comp 3 s⟩
/-- Its second component. -/
def dn (s : Rotor 2) : ℂ := ⟨-comp 2 s, comp 1 s⟩

theorem sq4 (s : Rotor 2) : comp 0 s ^ 2 + comp 1 s ^ 2 + comp 2 s ^ 2 + comp 3 s ^ 2 = 1 := by
  have h := comp_sq s
  rwa [Fin.sum_univ_four] at h

theorem up_dn_unit (s : Rotor 2) : normSq (up s) + normSq (dn s) = 1 := by
  simp only [up, dn, normSq_mk]; linear_combination sq4 s

/-- The double, as a vector: `ψ† σ ψ`. -/
def hopfV (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![2 * (x 1 * x 3 - x 0 * x 2), 2 * (x 0 * x 1 + x 2 * x 3), x 0 ^ 2 + x 3 ^ 2 - x 1 ^ 2 - x 2 ^ 2]

/-- **The double of a spinor**, `ψ ⊗ ψ̄` without its trace, is a rotor with three components. -/
def hopf (s : Rotor 2) : Rotor 1 := ⟨WithLp.toLp 2 (hopfV fun i => comp i s), by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  have h := sq4 s
  simp [Fin.sum_univ_three, hopfV]
  linear_combination (comp 0 s ^ 2 + comp 1 s ^ 2 + comp 2 s ^ 2 + comp 3 s ^ 2 + 1) * h⟩

theorem comp_hopf (i : Fin 3) (s : Rotor 2) : comp i (hopf s) = hopfV (fun i => comp i s) i := rfl

/-- The overlap `⟨ψ, ψ'⟩` of two spinors. -/
def overlap (s t : Rotor 2) : ℂ := (starRingEnd ℂ) (up s) * up t + (starRingEnd ℂ) (dn s) * dn t

/-- **The energy of the doubles is the chance `|⟨ψ, ψ'⟩|²`**: `s · s' = 2 |⟨ψ, ψ'⟩|² − 1`. -/
theorem dotR_hopf (s t : Rotor 2) : dotR (hopf s) (hopf t) = 2 * normSq (overlap s t) - 1 := by
  have hs := sq4 s
  have ht := sq4 t
  have e : dotR (hopf s) (hopf t) = comp 0 (hopf s) * comp 0 (hopf t) + comp 1 (hopf s) * comp 1 (hopf t) + comp 2 (hopf s) * comp 2 (hopf t) := by
    rw [dotR]; exact Fin.sum_univ_three _
  rw [e]
  simp [comp_hopf, hopfV, overlap, up, dn, normSq_apply]
  linear_combination (-(comp 0 t ^ 2 + comp 1 t ^ 2 + comp 2 t ^ 2 + comp 3 t ^ 2)) * hs - ht

/-- The spinor `(1, Y)`, made a unit, doubles to `rotorOf Y`. -/
theorem hopf_eq_rotorOf {s : Rotor 2} (h : up s ≠ 0) : hopf s = rotorOf (dn s / up s) := by
  refine rotor_ext fun k => ?_
  rw [comp_rotorOf, dir_div h, up_dn_unit]
  fin_cases k <;> simp [comp_hopf, hopfV, up, dn, normSq_apply] <;> ring

theorem continuous_hopf : Continuous hopf := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
  have h := fun i => continuous_comp (m := 2) i
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [hopfV] <;> fun_prop

/-- Every rotor is the double of a spinor. -/
theorem hopf_surjective : Function.Surjective hopf := by
  intro s
  have hs : comp 0 s ^ 2 + comp 1 s ^ 2 + comp 2 s ^ 2 = 1 := by
    have h := comp_sq s
    rwa [Fin.sum_univ_three] at h
  have mk : ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 → ∃ t : Rotor 2, ∀ i, comp i t = x i := fun x hx =>
    ⟨⟨WithLp.toLp 2 x, by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simpa using hx⟩, fun i => rfl⟩
  by_cases h : 1 + comp 2 s = 0
  · obtain ⟨t, ht⟩ := mk ![0, 1, 0, 0] (by simp [Fin.sum_univ_four])
    have h2 : comp 2 s = -1 := by linarith
    have h0 : comp 0 s = 0 := by nlinarith [sq_nonneg (comp 0 s), sq_nonneg (comp 1 s)]
    have h1 : comp 1 s = 0 := by nlinarith [sq_nonneg (comp 0 s), sq_nonneg (comp 1 s)]
    refine ⟨t, rotor_ext fun k => ?_⟩
    fin_cases k
    · show comp 0 (hopf t) = comp 0 s
      simp [comp_hopf, hopfV, ht, h0]
    · show comp 1 (hopf t) = comp 1 s
      simp [comp_hopf, hopfV, ht, h1]
    · show comp 2 (hopf t) = comp 2 s
      simp [comp_hopf, hopfV, ht, h2]
  · have hp : 0 < 1 + comp 2 s := lt_of_le_of_ne (by nlinarith [sq_nonneg (comp 0 s), sq_nonneg (comp 1 s), abs_le.1 (abs_comp_le 2 s)]) (Ne.symm h)
    set q := Real.sqrt (2 * (1 + comp 2 s)) with hq
    have hq2 : q ^ 2 = 2 * (1 + comp 2 s) := Real.sq_sqrt (by positivity)
    have hq0 : q ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    obtain ⟨t, ht⟩ := mk ![q / 2, comp 1 s / q, -comp 0 s / q, 0] (by
      simp [Fin.sum_univ_four]; field_simp; rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2]; linear_combination 4 * hs)
    refine ⟨t, rotor_ext fun k => ?_⟩
    fin_cases k
    · show comp 0 (hopf t) = comp 0 s
      simp [comp_hopf, hopfV, ht]; field_simp
    · show comp 1 (hopf t) = comp 1 s
      simp [comp_hopf, hopfV, ht]; field_simp
    · show comp 2 (hopf t) = comp 2 s
      simp [comp_hopf, hopfV, ht]; field_simp; rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2]; linear_combination (-4) * hs

/-! ## Uniform spinors double to uniform rotors -/

/-- The turn of space made by the spinor turn `a`. -/
def rotV (a : Fin 4 → ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(a 0 ^ 2 + a 1 ^ 2 - a 2 ^ 2 - a 3 ^ 2) * v 0 + 2 * (a 1 * a 2 + a 0 * a 3) * v 1 + 2 * (a 1 * a 3 - a 0 * a 2) * v 2,
    2 * (a 1 * a 2 - a 0 * a 3) * v 0 + (a 0 ^ 2 - a 1 ^ 2 + a 2 ^ 2 - a 3 ^ 2) * v 1 + 2 * (a 2 * a 3 + a 0 * a 1) * v 2,
    2 * (a 1 * a 3 + a 0 * a 2) * v 0 + 2 * (a 2 * a 3 - a 0 * a 1) * v 1 + (a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2 + a 3 ^ 2) * v 2]

/-- The product of two spinor turns (`suMat4_mul`). -/
def mulV (a x : Fin 4 → ℝ) : Fin 4 → ℝ := ![a 0 * x 0 - a 1 * x 1 - a 2 * x 2 - a 3 * x 3,
    a 0 * x 1 + a 1 * x 0 - (a 2 * x 3 - a 3 * x 2), a 0 * x 2 + a 2 * x 0 - (a 3 * x 1 - a 1 * x 3),
    a 0 * x 3 + a 3 * x 0 - (a 1 * x 2 - a 2 * x 1)]

theorem hopfV_mul (a x : Fin 4 → ℝ) : hopfV (mulV a x) = rotV a (hopfV x) := by
  funext i; fin_cases i <;> simp [hopfV, mulV, rotV] <;> ring

theorem exists_act (a : Rotor 2) : ∃ L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ s : Rotor 1,
    ∀ i, comp i (sphereMap (m := 1) L s) = rotV (fun j => comp j a) (fun j => comp j s) i := by
  have h := sq4 a
  obtain ⟨L, hL⟩ := exists_iso (n := 3)
    { toFun := rotV fun j => comp j a
      map_add' := fun x y => by funext i; fin_cases i <;> simp [rotV] <;> ring
      map_smul' := fun c x => by funext i; fin_cases i <;> simp [rotV] <;> ring } (fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, rotV, Matrix.cons_val]
    linear_combination (comp 0 a ^ 2 + comp 1 a ^ 2 + comp 2 a ^ 2 + comp 3 a ^ 2 + 1) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * h)
  exact ⟨L, fun s i => hL _ i⟩

theorem exists_rightMul (b : Rotor 2) : ∃ R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4), ∀ a : Rotor 2,
    ∀ i, comp i (sphereMap (m := 2) R a) = mulV (fun j => comp j a) (fun j => comp j b) i := by
  have h := sq4 b
  obtain ⟨R, hR⟩ := exists_iso (n := 4)
    { toFun := fun a => mulV a fun j => comp j b
      map_add' := fun x y => by funext i; fin_cases i <;> simp [mulV] <;> ring
      map_smul' := fun c x => by funext i; fin_cases i <;> simp [mulV] <;> ring } (fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, mulV, Matrix.cons_val]
    linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * h)
  exact ⟨R, fun s i => hR _ i⟩

/-- The spinor turn `a` acting on rotors. -/
def act (a : Rotor 2) (s : Rotor 1) : Rotor 1 := sphereMap (m := 1) (exists_act a).choose s

theorem comp_act (a : Rotor 2) (s : Rotor 1) (i : Fin 3) : comp i (act a s) = rotV (fun j => comp j a) (fun j => comp j s) i :=
  (exists_act a).choose_spec s i

theorem continuous_act : Continuous fun q : Rotor 2 × Rotor 1 => act q.1 q.2 := by
  have h2 := fun i => continuous_comp (m := 2) i
  have h1 := fun i => continuous_comp (m := 1) i
  have e : (fun q : Rotor 2 × Rotor 1 => ((act q.1 q.2 : Rotor 1) : EuclideanSpace ℝ (Fin 3))) =
      fun q => WithLp.toLp 2 (rotV (fun j => comp j q.1) (fun j => comp j q.2)) := by
    funext q
    ext i
    exact comp_act q.1 q.2 i
  refine continuous_induced_rng.2 ?_
  show Continuous fun q : Rotor 2 × Rotor 1 => ((act q.1 q.2 : Rotor 1) : EuclideanSpace ℝ (Fin 3))
  rw [e]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp [rotV] <;> fun_prop

/-- **Doubling a uniform spinor gives a uniform rotor.** -/
theorem map_hopf : (rotorMeasure 2).map hopf = rotorMeasure 1 := by
  have : IsProbabilityMeasure ((rotorMeasure 2).map hopf) := Measure.isProbabilityMeasure_map continuous_hopf.measurable.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map continuous_hopf.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have i1 : ∀ a, ∫ s, f (act a s) ∂rotorMeasure 1 = ∫ s, f s ∂rotorMeasure 1 := fun a => by
    have hm := (continuous_sphereMap (m := 1) (exists_act a).choose).measurable
    conv_rhs => rw [← map_sphereMap (m := 1) (exists_act a).choose]
    rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  have i2 : ∀ s, ∫ a, f (act a s) ∂rotorMeasure 2 = ∫ a, f (hopf a) ∂rotorMeasure 2 := fun s => by
    obtain ⟨b, rfl⟩ := hopf_surjective s
    obtain ⟨R, hR⟩ := exists_rightMul b
    have e : ∀ a, act a (hopf b) = hopf (sphereMap (m := 2) R a) := fun a => rotor_ext fun i => by
      rw [comp_act, comp_hopf, show (fun j => comp j (sphereMap (m := 2) R a)) = mulV (fun j => comp j a) (fun j => comp j b) from funext (hR a), hopfV_mul]
      rfl
    have hm := (continuous_sphereMap (m := 2) R).measurable
    simp only [e]
    conv_rhs => rw [← map_sphereMap (m := 2) R]
    exact (integral_map hm.aemeasurable (f := fun a => f (hopf a)) (f.continuous.comp continuous_hopf).aestronglyMeasurable).symm
  have hi : Integrable (Function.uncurry fun a s => f (act a s)) ((rotorMeasure 2).prod (rotorMeasure 1)) :=
    (f.continuous.comp continuous_act).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_integral_swap hi
  simp only [i1, i2, integral_const, probReal_univ, one_smul] at h
  exact h.symm

/-! ## The gap of a sheet of spinors -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The energy of a sheet of spinors glued by the chances `|⟨ψ_x, ψ_y⟩|²`. -/
def sheetE (J : V → V → ℝ) (ψ : V → Rotor 2) : ℝ := ∑ x, ∑ y, if x = y then 0 else J x y / 2 * (2 * normSq (overlap (ψ x) (ψ y)) - 1)

/-- The mean of `2 |⟨ψ_x, ψ_y⟩|² − 1` in the sheet: zero when the two spinors know nothing of each other. -/
def sheetPt (J : V → V → ℝ) (x y : V) : ℝ :=
  (∫ ψ, (2 * normSq (overlap (ψ x) (ψ y)) - 1) * Real.exp (sheetE J ψ) ∂spins V 2) / ∫ ψ, Real.exp (sheetE J ψ) ∂spins V 2

/-- **A sheet of spinors, doubled, is a sheet of rotors.** -/
theorem sheetPt_eq (J : V → V → ℝ) (x y : V) : sheetPt J x y = twoPt 1 J x y := by
  have hmp : MeasurePreserving (fun (ψ : V → Rotor 2) x => hopf (ψ x)) (spins V 2) (spins V 1) :=
    measurePreserving_pi _ _ fun _ => ⟨continuous_hopf.measurable, map_hopf⟩
  have hE : ∀ ψ : V → Rotor 2, sheetE J ψ = totE J 0 fun x => hopf (ψ x) := fun ψ => by
    simp only [sheetE, totE, pairE, dotR_hopf, zero_mul, add_zero]
  have key : ∀ F : (V → Rotor 1) → ℝ, Continuous F → RH.RotorLeeYang.ev J 0 F = ∫ ψ, F (fun x => hopf (ψ x)) * Real.exp (sheetE J ψ) ∂spins V 2 := fun F hF => by
    have hc : Continuous fun s : V → Rotor 1 => F s * Real.exp (totE J 0 s) := hF.mul (Real.continuous_exp.comp (continuous_totE J 0))
    rw [RH.RotorLeeYang.ev, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    simp only [hE]
  rw [twoPt, key _ (continuous_dotR x y), key _ continuous_const, sheetPt]
  simp only [dotR_hopf, one_mul]

/-- **Glued on a sheet and doubled, spinors have a gap, at every coupling.** -/
theorem spinor_sheet_gap {β : ℝ} (hβ : 0 ≤ β) : ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (L : ℕ) [NeZero L] (x y : ZMod L × ZMod L),
    |sheetPt (torusJ L β) x y| ≤ A * Real.exp (-μ * torusDist L x y) := by
  obtain ⟨A, μ, hA, hμ, h⟩ := rotorGap2D 0 β hβ
  exact ⟨A, μ, hA, hμ, fun L _ x y => by rw [sheetPt_eq]; exact h L x y⟩

end RH.DiracTwistor
