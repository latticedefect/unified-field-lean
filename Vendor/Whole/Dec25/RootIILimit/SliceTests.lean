import Vendor.Whole.Dec25.RootIILimit.Existence
import Vendor.Whole.Dec25.RootIILimit.CausalLocal

/-!
# The field `tests` of `CoreInputs`, and locality at one time at a finite number of points

* **`uniformTests_vac0`, `uniformTests_seed`**: `UniformTests` for the two families of starting vectors of `CoreInputs` and `CoreInputs'`, for every lattice evolution, every coupling
  and every phase, when the insertions of each field are bounded uniformly in the number of points. This is `uniformTests_of_bounded` (`Words.lean`) applied; the bound there is
  `L · sup|h| · sup_n ‖A n v‖`.
* `bounded_of_renormalised`: `Renormalised` gives that bound for all small `ħ`, one `δ` for all fields.
* **`not_uniformTests_unbounded`**: for large `ħ` it does not: for the insertions `A n v = n` (constants) `UniformTests` is false, for every lattice evolution. So the bound has to be asked.
* `latU_comm`: at one time **any** two insertions commute, exactly, at each number of points: both are multiplications. That the arcs are disjoint is not used, so this says nothing
  about arcs. **`latU_local`** does: an insertion at the time `τ` commutes with every operator that acts, at the time `τ`, only on the points outside its arc, multiplications and
  unitary operators of single points alike. This is locality at one time at a finite number of points; it is **not** the property `LatticeLocal`, which compares two times.

Used by name: `uniformTests_of_bounded`, `latU` (`Words.lean`), `seed`, `vac0` (`Existence.lean`), `gens`, `gens_commute`, `phaseOp_eq_mulOp`, `dependsOn_phaseFn` (`CausalLocal.lean`).
New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. Continuity in the test function -/

section tests

variable {g c : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-- **`CoreInputs.tests`**, for bounded insertions. -/
theorem uniformTests_vac0 (hL : 0 < L) (hV : ∀ n, IsLatticeFlow T L g c n (V n)) (hA : ∀ τ v, ∃ C, ∀ n, ‖(A τ n v).1‖ ≤ C) :
    UniformTests L A V (vac0 T g) :=
  uniformTests_of_bounded (laws_of_flow hV) hL (fun _ _ => (norm_vac _ _ _).le) hA

/-- **`CoreInputs'.tests`**, for bounded insertions and every phase of the reference states. -/
theorem uniformTests_seed (hL : 0 < L) (hV : ∀ n, IsLatticeFlow T L g c n (V n)) (hA : ∀ τ v, ∃ C, ∀ n, ‖(A τ n v).1‖ ≤ C) (θ : ℕ → ℝ → ℝ) :
    UniformTests L A V (seed T g V θ) :=
  uniformTests_of_bounded (laws_of_flow hV) hL (fun n σ => by rw [seed, LinearIsometryEquiv.norm_map, norm_latRef]) hA

end tests

/-- `Renormalised` bounds the insertions uniformly in the number of points, for all small `ħ`. -/
theorem bounded_of_renormalised {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {f : ℕ → Obs} (H : Renormalised Z A f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ∀ v, ∃ C, ∀ n, ‖(A ħ n v).1‖ ≤ C := by
  obtain ⟨δ, h1, h2⟩ := H.A_classical 1 one_pos
  refine ⟨δ, h1, fun ħ a b v => ⟨1 + ‖(f v).1‖, fun n => (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_⟩⟩
  have h3 := h2 ħ a b n v z
  have h4 := (f v).1.norm_coe_le_norm z
  rw [Real.norm_eq_abs] at h4 ⊢
  have := abs_sub_abs_le_abs_sub ((A ħ n v).1 z) ((f v).1 z)
  linarith

/-- The constant observable. -/
def constObs (a : ℝ) : Obs := ⟨BoundedContinuousFunction.const ℍ a, fun _ _ => rfl⟩

/-- The constant test function. -/
def constTest (L a : ℝ) : Test L := ⟨fun _ => a, contDiff_const, fun _ => rfl⟩

theorem smear_const (hL : 0 < L) (n v : ℕ) (a : ℝ) (z : Fin (n + 1) → ℍ) :
    smear L (fun n _ => constObs n) n v (constTest L a) z = L * a * n := by
  rw [smear_apply]
  show ∑ _i : Fin (n + 1), L / (n + 1) * a * (n : ℝ) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Without a bound on the insertions `UniformTests` fails**: for the insertions `A n v = n`, whatever the evolution and the starting vectors of norm one. -/
theorem not_uniformTests_unbounded {ι : Type*} [Nonempty ι] (hL : 0 < L) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V)
    {ω : ∀ n, ι → HN (n + 1)} (hω : ∀ n i, ‖ω n i‖ = 1) : ¬ UniformTests L (fun _ n _ => constObs n) V ω := fun H => by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨r, δ, hδ, h1⟩ := H i [] 0 0 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  -- a constant test function, as small as one likes, that turns the phase by `π` at the number `m`
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (Real.pi / (L * δ)))
  have hm1 : (N : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm2 : Real.pi / (L * δ) < m := (le_max_right _ _).trans_lt hm
  have hm0 : (0 : ℝ) < m := (Nat.cast_nonneg N).trans_lt hm1
  set a : ℝ := Real.pi / (L * m) with ha
  have ha0 : 0 < a := by positivity
  have haδ : a ≤ δ := by
    rw [ha, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hm2
    linarith
  have hs : Test.Small r δ (constTest L a) := fun j _ x => by
    show |iteratedDeriv j (fun _ => a) x| ≤ δ
    rw [iteratedDeriv_const]
    split_ifs
    · rwa [abs_of_pos ha0]
    · simpa using hδ.le
  have h2 := hN m (by exact_mod_cast hm1.le) _ hs
  have e1 : ∀ y : HN (m + 1), phaseOp (smear L (fun n _ => constObs n) m 0 (constTest L a)) y = -y := fun y => by
    refine Lp.ext ?_
    filter_upwards [phaseOp_ae (smear L (fun n _ => constObs n) m 0 (constTest L a)) y, Lp.coeFn_neg y] with z k1 k2
    rw [k1, k2, smear_const hL, Pi.neg_apply]
    have : L * a * m = Real.pi := by rw [ha]; field_simp
    rw [this, Complex.exp_pi_mul_I]
    ring
  have e2 : latU m (fun _ n _ => constObs n) (V m) (0, 0, constTest L a) (ω m i) = -ω m i := by
    show V m 0 0 (phaseOp _ (V m 0 0 (ω m i))) = _
    rw [hV.1]
    exact e1 _
  have h3 : ‖latU m (fun _ n _ => constObs n) (V m) (0, 0, constTest L a) (ω m i) - ω m i‖ ≤ 1 := h2
  rw [e2, show -ω m i - ω m i = (-2 : ℂ) • ω m i by module, norm_smul, hω] at h3
  norm_num at h3

/-! ## 2. One time -/

section one

variable (n : ℕ) (A : ℝ → ℕ → ℕ → Obs) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-- **At one time any two insertions commute**, at each number of points, whatever the supports. -/
theorem latU_comm (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) (τ : ℝ) (v u : ℕ) (h k : Test L) (x : HN (n + 1)) :
    latU n A V (τ, v, h) (latU n A V (τ, u, k) x) = latU n A V (τ, u, k) (latU n A V (τ, v, h) x) := by
  have e : ∀ y, V τ 0 (V 0 τ y) = y := fun y => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (h2 τ 0 τ)
    rw [h1] at this
    exact this
  show V 0 τ (phaseOp _ (V τ 0 (V 0 τ (phaseOp _ (V τ 0 x))))) = V 0 τ (phaseOp _ (V τ 0 (V 0 τ (phaseOp _ (V τ 0 x)))))
  rw [e, e, phaseOp_comm]

/-- The points of the lattice that the test function sees. -/
def arc (h : Test L) : Set (Fin (n + 1)) := {i | h.1 (i * (L / (n + 1))) ≠ 0}

/-- The smeared field is a function of the points of its arc. -/
theorem dependsOn_smear (B : ℕ → ℕ → Obs) (v : ℕ) (h : Test L) : DependsOn (smear L B n v h) (arc n h) := fun x y hxy => by
  rw [smear_apply, smear_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : h.1 (i * (L / (n + 1))) = 0
  · rw [hi]; ring
  · rw [hxy i hi]

/-- **Locality at one time at a finite number of points.** `G` acts only on points outside the arc of `h`: it is a function of them, or a product of unitary operators of single
points. Moved to the time `τ` it commutes with the insertion of `h` at the time `τ`. -/
theorem latU_local (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) (τ : ℝ) (v : ℕ) (h : Test L) {S : Set (Fin (n + 1))}
    (hS : Disjoint (arc n h) S) {G : HN (n + 1) →L[ℂ] HN (n + 1)} (hG : G ∈ gens S) (x : HN (n + 1)) :
    latU n A V (τ, v, h) (V 0 τ (G (V τ 0 x))) = V 0 τ (G (V τ 0 (latU n A V (τ, v, h) x))) := by
  have e : ∀ y, V τ 0 (V 0 τ y) = y := fun y => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (h2 τ 0 τ)
    rw [h1] at this
    exact this
  show V 0 τ (phaseOp _ (V τ 0 (V 0 τ (G (V τ 0 x))))) = V 0 τ (G (V τ 0 (V 0 τ (phaseOp _ (V τ 0 x)))))
  rw [e, e, phaseOp_eq_mulOp]
  have k := gens_commute hS (Or.inl ⟨phaseFn (smear L (A τ) n v h), dependsOn_phaseFn (dependsOn_smear n (A τ) v h), rfl⟩) hG
  exact congrArg (V 0 τ) (congrArg (fun F : HN (n + 1) →L[ℂ] HN (n + 1) => F (V τ 0 x)) k.eq)

end one

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.uniformTests_vac0
#print axioms RH.GravityLaw.RootIILimit.uniformTests_seed
#print axioms RH.GravityLaw.RootIILimit.bounded_of_renormalised
#print axioms RH.GravityLaw.RootIILimit.not_uniformTests_unbounded
#print axioms RH.GravityLaw.RootIILimit.latU_comm
#print axioms RH.GravityLaw.RootIILimit.latU_local
