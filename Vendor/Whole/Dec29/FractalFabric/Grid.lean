import Vendor.Whole.Dec29.FractalFabric.Walls
import Vendor.Whole.Dec23.CubeGlue.FluxSum
import Vendor.Whole.Dec25.WeakCoupling.SpaceDecimation

/-!
# On the lattice `(ℤ/L)⁴`: the links of one direction never soften the rest

Tom, 2026-12-29: "Count on ℤ⁴ / Count idle walls against turn-carrying surfaces on blocks of the real 4D grid".

Wilson's lattice of SU(2) in four dimensions, any side `L`, any coupling `β p ≥ 0` on each face. Choose a direction `ν` and hold all links of the other three. A face that contains `ν` has exactly two links along `ν`, so it is a wall between two sites (`face_wall`), and the free links along `ν` are the free elements of `Walls.lean`.

* `heavy ν β V`: the weight of all faces that contain `ν`, their links along `ν` free, the other links held at `V`.
* **`heavy_le`**: `heavy ν β V ≤ heavy ν β 1` for every `V`. However the other links turn, the links along `ν` only add to the price of the turn: they give stiffness back and never take any.
* **`stiffer`**: so relative to no turn, the whole weight of `V` is at most what its own faces, those without `ν`, give.
* **`grid_le`**: averaged over the other links, with any further weight `H ≥ 0` that does not see `ν`.

This is at every coupling and in every volume. It is one direction at a time: two free directions share faces, and a face between two free directions is not a wall. To leading order at weak coupling the two directions off a sheet separate exactly (`Count.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OffSheet

open MeasureTheory StatementsV3 Finset RH.SharedLink RH.CubeGlue YMCentre.Toy2D
open scoped Matrix

/-! ## The rotation of a wall -/

/-- `vec (A h B) = turnM A B (vec h)`. -/
def turnM (A B : SUN 2) : M4 :=
  !![c0 A, -c1 A, -c2 A, -c3 A; c1 A, c0 A, c3 A, -c2 A; c2 A, -c3 A, c0 A, c1 A; c3 A, c2 A, -c1 A, c0 A] *
    !![c0 B, -c1 B, -c2 B, -c3 B; c1 B, c0 B, -c3 B, c2 B; c2 B, c3 B, c0 B, -c1 B; c3 B, -c2 B, c1 B, c0 B]

lemma rot_left (A : SUN 2) : Rot !![c0 A, -c1 A, -c2 A, -c3 A; c1 A, c0 A, c3 A, -c2 A; c2 A, -c3 A, c0 A, c1 A; c3 A, c2 A, -c1 A, c0 A] := by
  have h := sum_sq A
  unfold Rot
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> linarith

lemma rot_right (B : SUN 2) : Rot !![c0 B, -c1 B, -c2 B, -c3 B; c1 B, c0 B, -c3 B, c2 B; c2 B, c3 B, c0 B, -c1 B; c3 B, -c2 B, c1 B, c0 B] := by
  have h := sum_sq B
  unfold Rot
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> linarith

lemma turnM_rot (A B : SUN 2) : Rot (turnM A B) := (rot_left A).mul (rot_right B)

lemma turnM_one : turnM 1 1 = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := c_one
  unfold turnM
  rw [h0, h1, h2, h3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

lemma vec_turn (A h B : SUN 2) (a : Fin 4) : vec (A * h * B) a = ∑ b, turnM A B a b * vec h b := by
  unfold turnM
  fin_cases a <;> simp [vec, Matrix.mul_apply, Fin.sum_univ_four, c0_mul, c1_mul, c2_mul, c3_mul] <;> ring

/-- The half trace of `g (A h B)⁻¹`. -/
lemma trace_wall (g h A B : SUN 2) : c0 (g * (A * h * B)⁻¹) = bil (vec g) (turnM A B) (vec h) := by
  have e : ∀ k : SUN 2, c0 (g * k⁻¹) = ∑ a, vec g a * vec k a := fun k => by
    rw [c0_mul, c0_inv, c1_inv, c2_inv, c3_inv]; simp [vec, Fin.sum_univ_four]
  rw [e]
  unfold bil
  exact sum_congr rfl fun a _ => by rw [vec_turn, mul_sum]; exact sum_congr rfl fun b _ => by ring

/-! ## The lattice -/

variable {L : ℕ}

/-- The links along `ν` are `φ`, the others those of `V`. -/
def setDir (ν : Fin 4) (V : LatticeConfig 2 L) (φ : LatticeSite L → SUN 2) : LatticeConfig 2 L := fun x μ => if μ = ν then φ x else V x μ

/-- The configuration with no turn. -/
def still : LatticeConfig 2 L := fun _ _ => 1

/-- A face that contains `ν`, as a wall. -/
def wallOf (ν : Fin 4) (V : LatticeConfig 2 L) (p : Face L) : Wall (LatticeSite L) :=
  if p.2.1.2 = ν then ⟨latticeShift p.1 p.2.1.1, p.1, turnM (V p.1 p.2.1.1)⁻¹ (V (latticeShift p.1 ν) p.2.1.1)⟩
  else ⟨p.1, latticeShift p.1 p.2.1.2, turnM (V p.1 p.2.1.2) (V (latticeShift p.1 ν) p.2.1.2)⁻¹⟩

lemma wallOf_rot (ν : Fin 4) (V : LatticeConfig 2 L) (p : Face L) : Rot (wallOf ν V p).M := by
  unfold wallOf; split_ifs <;> exact turnM_rot _ _

lemma wallOf_still (ν : Fin 4) (V : LatticeConfig 2 L) (p : Face L) : wallOf ν still p = flat (wallOf ν V p) := by
  unfold wallOf flat still; split_ifs <;> simp [turnM_one]

/-- **A face that contains `ν` is a wall between two links along `ν`.** -/
theorem face_wall (ν : Fin 4) (V : LatticeConfig 2 L) (φ : LatticeSite L → SUN 2) (p : Face L) (hp : p.2.1.1 = ν ∨ p.2.1.2 = ν) :
    c0 (hol (setDir ν V φ) p) = val (wallOf ν V p) φ := by
  obtain ⟨x, ⟨⟨μ, σ⟩, hlt⟩⟩ := p
  simp only at hlt hp
  unfold hol plaquetteHolonomy wallOf val setDir
  by_cases hs : σ = ν
  · subst hs
    have hμ : μ ≠ σ := ne_of_lt hlt
    simp only [hμ, if_true, if_false]
    rw [← trace_wall, show V x μ * φ (latticeShift x μ) * (V (latticeShift x σ) μ)⁻¹ * (φ x)⁻¹ = V x μ * (φ (latticeShift x μ) * ((V (latticeShift x σ) μ)⁻¹ * (φ x)⁻¹)) by group, half_comm]
    congr 1; group
  · have hμ : μ = ν := hp.resolve_right hs
    subst hμ
    simp only [hs, if_true, if_false]
    rw [← trace_wall]
    congr 1; group

/-- The faces that contain `ν`. -/
def around (L : ℕ) [NeZero L] (ν : Fin 4) : Finset (Face L) := univ.filter fun p => p.2.1.1 = ν ∨ p.2.1.2 = ν

variable [NeZero L]

/-- The weight of all faces that contain `ν`, the links along `ν` free and the others held at `V`. -/
def heavy (ν : Fin 4) (β : Face L → ℝ) (V : LatticeConfig 2 L) : ℝ := ∫ φ, ∏ p ∈ around L ν, plaqWeight (β p) (hol (setDir ν V φ) p) ∂HV (LatticeSite L)

lemma heavy_eq (ν : Fin 4) (β : Face L → ℝ) (V : LatticeConfig 2 L) : heavy ν β V = ∫ φ, ∏ p ∈ around L ν, Real.exp (β p * val (wallOf ν V p) φ) ∂HV (LatticeSite L) := by
  unfold heavy
  congr 1; funext φ
  refine prod_congr rfl fun p hp => ?_
  rw [← face_wall ν V φ p (mem_filter.1 hp).2]
  unfold plaqWeight
  rw [halfReTr_eq]

/-- **The links of one direction are heaviest where the others do not turn**: SU(2) on `(ℤ/L)⁴`, every side, every coupling, every configuration of the others. -/
theorem heavy_le (ν : Fin 4) {β : Face L → ℝ} (hβ : ∀ p, 0 ≤ β p) (V : LatticeConfig 2 L) : heavy ν β V ≤ heavy ν β still := by
  rw [heavy_eq, heavy_eq]
  simp only [wallOf_still ν V]
  exact walls_le (around L ν) (wallOf ν V) (wallOf_rot ν V) (W := fun p t => Real.exp (β p * t)) fun p => wilson (hβ p)

/-- The weight of the faces that do not contain `ν`. -/
def sheet (ν : Fin 4) (β : Face L → ℝ) (V : LatticeConfig 2 L) : ℝ := ∏ p ∈ univ \ around L ν, plaqWeight (β p) (hol V p)

lemma sheet_pos (ν : Fin 4) (β : Face L → ℝ) (V : LatticeConfig 2 L) : 0 < sheet ν β V := prod_pos fun _ _ => Real.exp_pos _

/-- **The free links along `ν` only make the rest stiffer**: against no turn, the whole weight is at most that of the faces without `ν`. -/
theorem stiffer (ν : Fin 4) {β : Face L → ℝ} (hβ : ∀ p, 0 ≤ β p) (V : LatticeConfig 2 L) :
    sheet ν β V * heavy ν β V * sheet ν β still ≤ sheet ν β still * heavy ν β still * sheet ν β V := by
  have h := mul_le_mul_of_nonneg_left (heavy_le ν hβ V) (mul_pos (sheet_pos ν β V) (sheet_pos ν β still)).le
  linarith

/-! ## Averaged over the other links -/

lemma continuous_setDir (ν : Fin 4) : Continuous fun q : LatticeConfig 2 L × (LatticeSite L → SUN 2) => setDir ν q.1 q.2 := by
  refine continuous_pi fun x => continuous_pi fun μ => ?_
  unfold setDir
  split_ifs
  · exact (continuous_apply x).comp continuous_snd
  · exact (continuous_apply μ).comp ((continuous_apply x).comp continuous_fst)

/-- The links along `ν`, drawn anew, first. -/
theorem draw (ν : Fin 4) {F : LatticeConfig 2 L → ℝ} (hF : Continuous F) : ∫ U, F U ∂latticeHaar 2 L = ∫ U, ∫ φ, F (setDir ν U φ) ∂HV (LatticeSite L) ∂latticeHaar 2 L := by
  have m := RH.TransferOperator.measurePreserving_curry (ι := LatticeSite L) (κ := Fin 4) (sunHaar 2)
  have flat : ∀ G : LatticeConfig 2 L → ℝ, ∫ U, G U ∂latticeHaar 2 L = ∫ U : LatticeSite L × Fin 4 → SUN 2, G (fun x μ => U (x, μ)) ∂(RH.WeakCoupling.hM (LatticeSite L × Fin 4)) := fun G =>
    (m.integral_comp' (f := MeasurableEquiv.curry (LatticeSite L) (Fin 4) (SUN 2)) G).symm
  have hι : Function.Injective fun x : LatticeSite L => (x, ν) := fun x y h => (Prod.mk.inj h).1
  have c1 : Continuous fun U : LatticeSite L × Fin 4 → SUN 2 => F fun x μ => U (x, μ) := hF.comp (by fun_prop)
  rw [flat, flat, RH.WeakCoupling.integral_ovr hι c1]
  congr 1; funext U; congr 1; funext φ; congr 1; funext x μ
  unfold setDir
  by_cases h : μ = ν
  · subst h; rw [if_pos rfl]; exact RH.WeakCoupling.ovr_in hι U φ x
  · rw [if_neg h]; exact RH.WeakCoupling.ovr_out U φ fun k hk => h (Prod.mk.inj hk).2.symm

/-- **Averaged over the other links**, with any weight `H ≥ 0` that does not see `ν`. -/
theorem grid_le (ν : Fin 4) {β : Face L → ℝ} (hβ : ∀ p, 0 ≤ β p) {H : LatticeConfig 2 L → ℝ} (hc : Continuous H) (h0 : ∀ U, 0 ≤ H U) (hν : ∀ U φ, H (setDir ν U φ) = H U) :
    ∫ U, H U * ∏ p ∈ around L ν, plaqWeight (β p) (hol U p) ∂latticeHaar 2 L ≤ (∫ U, H U ∂latticeHaar 2 L) * heavy ν β still := by
  have cw : ∀ p : Face L, Continuous fun U : LatticeConfig 2 L => plaqWeight (β p) (hol U p) := fun p => by
    unfold plaqWeight
    simp only [halfReTr_eq]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_c0.comp (continuous_face p)))
  have cP : Continuous fun U : LatticeConfig 2 L => ∏ p ∈ around L ν, plaqWeight (β p) (hol U p) := continuous_finsetProd _ fun p _ => cw p
  have ci : ∀ {F : LatticeConfig 2 L → ℝ}, Continuous F → Integrable F (latticeHaar 2 L) := fun hF => hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [draw ν (F := fun U => H U * ∏ p ∈ around L ν, plaqWeight (β p) (hol U p)) (hc.mul cP), ← integral_mul_const]
  have e : ∀ U, ∫ φ, H (setDir ν U φ) * ∏ p ∈ around L ν, plaqWeight (β p) (hol (setDir ν U φ) p) ∂HV (LatticeSite L) = H U * heavy ν β U := fun U => by
    simp only [hν]; rw [integral_const_mul]; rfl
  simp only [e]
  have ch : Continuous fun U : LatticeConfig 2 L => heavy ν β U := by
    have h1 : Continuous (Function.uncurry fun (U : LatticeConfig 2 L) (φ : LatticeSite L → SUN 2) => ∏ p ∈ around L ν, plaqWeight (β p) (hol (setDir ν U φ) p)) := cP.comp (continuous_setDir ν)
    have h2 := continuous_parametric_integral_of_continuous (μ := HV (LatticeSite L)) h1 isCompact_univ
    simp only [Measure.restrict_univ] at h2
    exact h2
  exact integral_mono (ci (hc.mul ch)) (ci (hc.mul continuous_const)) fun U => mul_le_mul_of_nonneg_left (heavy_le ν hβ U) (h0 U)

/-- **The whole partition function**: at most that of the three-dimensional sheets without `ν`, times what the links along `ν` weigh over sheets that do not turn. -/
theorem whole_le (ν : Fin 4) {β : Face L → ℝ} (hβ : ∀ p, 0 ≤ β p) :
    ∫ U, ∏ p, plaqWeight (β p) (hol U p) ∂latticeHaar 2 L ≤ (∫ U, sheet ν β U ∂latticeHaar 2 L) * heavy ν β still := by
  have cs : Continuous fun U : LatticeConfig 2 L => sheet ν β U := by
    refine continuous_finsetProd _ fun p _ => ?_
    unfold plaqWeight
    simp only [halfReTr_eq]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_c0.comp (continuous_face p)))
  have h := grid_le ν hβ cs (fun U => (sheet_pos ν β U).le) fun U φ => by
    refine prod_congr rfl fun p hp => ?_
    have hp' : ¬(p.2.1.1 = ν ∨ p.2.1.2 = ν) := fun hh => (mem_sdiff.1 hp).2 (mem_filter.2 ⟨mem_univ _, hh⟩)
    push Not at hp'
    congr 1
    unfold hol plaquetteHolonomy setDir
    simp [hp'.1, hp'.2]
  refine le_of_eq_of_le ?_ h
  congr 1; funext U
  exact (prod_sdiff (subset_univ (around L ν))).symm

end RH.OffSheet

end

#print axioms RH.OffSheet.means_le
#print axioms RH.OffSheet.walls_le
#print axioms RH.OffSheet.face_wall
#print axioms RH.OffSheet.heavy_le
#print axioms RH.OffSheet.stiffer
#print axioms RH.OffSheet.grid_le
#print axioms RH.OffSheet.whole_le
