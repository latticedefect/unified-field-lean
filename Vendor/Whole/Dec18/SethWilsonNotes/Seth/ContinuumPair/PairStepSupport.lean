import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements

/-! # What `PairStep` uses of the Yang-Mills specification modules

`PairStep` imports `YMSpec.OSReconstruction`, `YMSpec.V3Content` and `YMCentre.Reflection.ShiftedLogConvex` of its
source repository. This module supplies the declarations of them that it uses, and nothing else of them.

* `YMSpec.wilsonSchwingerApprox`: the raw `n`-point moment of lattice observables under the Wilson measure.
* `YMSpec.V3Content.latticeCov`: the covariance of the Wilson density at two sites.
* `YMSpec.V3Content.wE_lin4`, `renorm_connected`: linearity of the Wilson mean, and the connected pair of two affine
  images of observables.
* `YMCentre.Reflection.wilsonExpectation_configShift`: translation invariance of the Wilson mean.
* `YMSpec.ContinuumSchwingerPairData`: the fields of the continuum schedule data that the pair statement uses.

Why it is here: `YMCentre.Continuum.PairStep` turns the two-point step of the continuum limit into a statement about
`latticeCov`. -/

-- PORT: the three source modules are not on disk. `wilsonSchwingerApprox` and `latticeCov` are written from the packet's
-- README.md and ../ContinuumMap/MAP.md, which give their bodies; `wilsonExpectation_configShift` and its lemmas are the
-- copy of ShiftedLogConvex inside WTProducts.lean of the r36-wilson-blocks packet; the other proofs are new.

set_option autoImplicit false

noncomputable section

open MeasureTheory StatementsV3

namespace YMCentre.Reflection

theorem measurePreserving_configShift (N L : ℕ) [NeZero L] (z : LatticeSite L) :
    MeasurePreserving (configShift z) (latticeHaar N L) (latticeHaar N L) := by
  have hm : Measurable (configShift z : LatticeConfig N L → LatticeConfig N L) :=
    measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun μ => by
      have h1 : Measurable (fun U : LatticeConfig N L => U (x + z)) := measurable_pi_apply (x + z)
      have h2 : Measurable (fun v : Fin 4 → SUN N => v μ) := measurable_pi_apply μ
      exact h2.comp h1
  have hpre : ∀ s : LatticeSite L → Set (Fin 4 → SUN N),
      (configShift z : LatticeConfig N L → LatticeConfig N L) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun y => s (y - z)) := fun s => by
    ext U; simp only [Set.mem_preimage, Set.mem_univ_pi]; refine ⟨fun h y => ?_, fun h x => ?_⟩
    · have hy : U (y - z + z) ∈ s (y - z) := h (y - z); rwa [sub_add_cancel] at hy
    · have hx := h (x + z); rw [add_sub_cancel_right] at hx; exact hx
  refine ⟨hm, ?_⟩; conv_rhs => unfold latticeHaar
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre s, latticeHaar, Measure.pi_pi]
  refine (Fintype.prod_bijective (Equiv.addRight z) (Equiv.addRight z).bijective _ _ fun x => ?_).symm
  have hxz : Equiv.addRight z x - z = x := add_sub_cancel_right x z; rw [hxz]

theorem wilsonAction_configShift (N L : ℕ) [NeZero L] (β : ℝ) (z : LatticeSite L)
    (U : LatticeConfig N L) : wilsonAction N L β (configShift z U) = wilsonAction N L β U := by
  unfold wilsonAction; refine congrArg (β * ·)
    (Fintype.sum_bijective (Equiv.addRight z) (Equiv.addRight z).bijective _ _ fun x => ?_)
  exact (localWilsonDensity_configShift N L U x z).symm

theorem configShift_neg_left {N L : ℕ} (z : LatticeSite L) (U : LatticeConfig N L) :
    configShift (-z) (configShift z U) = U := by
  funext x μ; simp only [configShift, neg_add_cancel_right]

theorem configShift_neg_right {N L : ℕ} (z : LatticeSite L) (U : LatticeConfig N L) :
    configShift z (configShift (-z) U) = U := by
  funext x μ; simp only [configShift, add_neg_cancel_right]

/-- Translation of configurations by `z`, as a measurable equivalence. -/
def configShiftEquiv (N L : ℕ) [NeZero L] (z : LatticeSite L) : LatticeConfig N L ≃ᵐ LatticeConfig N L where
  toFun := configShift z
  invFun := configShift (-z)
  left_inv := configShift_neg_left z
  right_inv := configShift_neg_right z
  measurable_toFun := (measurePreserving_configShift N L z).measurable
  measurable_invFun := (measurePreserving_configShift N L (-z)).measurable

/-- The Wilson mean is invariant under translations of the torus. -/
theorem wilsonExpectation_configShift (N L : ℕ) [NeZero L] (β : ℝ) (z : LatticeSite L)
    (F : LatticeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F (configShift z U)) = wilsonExpectation N L β F := by
  unfold wilsonExpectation; congr 1
  have key := (measurePreserving_configShift N L z).integral_comp' (f := configShiftEquiv N L z)
    (fun V => F V * Real.exp (-wilsonAction N L β V))
  have h : ∀ U, configShiftEquiv N L z U = configShift z U := fun _ => rfl
  simp only [h, wilsonAction_configShift] at key; exact key

end YMCentre.Reflection

namespace YMSpec

/-- The raw `n`-point moment `E[∏ i, latObs (ops i) (continuumToLattice L a (xs i))]` of the Wilson measure. -/
def wilsonSchwingerApprox (N L : ℕ) (hL : 0 < L) (a β : ℝ) {Obs : Type}
    (latObs : Obs → LatticeSite L → LatticeConfig N L → ℝ) (n : ℕ) (ops : Fin n → Obs)
    (xs : Fin n → Spacetime4D) : ℝ :=
  @wilsonExpectation N L ⟨hL.ne'⟩ β (fun U => ∏ i : Fin n, latObs (ops i) (continuumToLattice L a (xs i)) U)

namespace V3Content

/-- The covariance of the Wilson density at the sites `y`, `y'`. -/
def latticeCov (N L : ℕ) (hL : 0 < L) (β : ℝ) (y y' : LatticeSite L) : ℝ :=
  @wilsonExpectation N L ⟨hL.ne'⟩ β (fun U => localWilsonDensity N L U y * localWilsonDensity N L U y') -
    @wilsonExpectation N L ⟨hL.ne'⟩ β (fun U => localWilsonDensity N L U y) *
      @wilsonExpectation N L ⟨hL.ne'⟩ β (fun U => localWilsonDensity N L U y')

section

variable {N L : ℕ} [NeZero L] (β : ℝ)

theorem integrable_boltzmann {F : LatticeConfig N L → ℝ} (hF : Continuous F) :
    Integrable (fun U => F U * Real.exp (-wilsonAction N L β U)) (latticeHaar N L) :=
  (hF.mul (Real.continuous_exp.comp (wilsonAction_continuous N L β).neg)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem wE_add {F G : LatticeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonExpectation N L β (fun U => F U + G U) = wilsonExpectation N L β F + wilsonExpectation N L β G := by
  unfold wilsonExpectation
  simp only [add_mul]
  rw [integral_add (integrable_boltzmann β hF) (integrable_boltzmann β hG), add_div]

theorem wE_const_mul (c : ℝ) (F : LatticeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => c * F U) = c * wilsonExpectation N L β F := by
  unfold wilsonExpectation
  simp only [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

/-- The Wilson mean of a linear combination of three continuous observables and a constant. -/
theorem wE_lin4 (a b c d : ℝ) (A B C : LatticeConfig N L → ℝ) (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) :
    wilsonExpectation N L β (fun U => a * A U + b * B U + c * C U + d) =
      a * wilsonExpectation N L β A + b * wilsonExpectation N L β B + c * wilsonExpectation N L β C + d := by
  have h1 : Continuous fun U => a * A U := continuous_const.mul hA
  have h2 : Continuous fun U => b * B U := continuous_const.mul hB
  have h3 : Continuous fun U => c * C U := continuous_const.mul hC
  rw [wE_add β ((h1.add h2).add h3) continuous_const, wE_add β (h1.add h2) h3, wE_add β h1 h2,
    wE_const_mul, wE_const_mul, wE_const_mul, wilsonExpectation_const]

/-- The connected pair of `z (A - c)` and `z (B - c)` is `z ^ 2` times that of `A` and `B`. -/
theorem renorm_connected (z c : ℝ) (A B : LatticeConfig N L → ℝ) (hA : Continuous A) (hB : Continuous B) :
    wilsonExpectation N L β (fun U => z * (A U - c) * (z * (B U - c))) -
        wilsonExpectation N L β (fun U => z * (A U - c)) * wilsonExpectation N L β (fun U => z * (B U - c)) =
      z ^ 2 * (wilsonExpectation N L β (fun U => A U * B U) -
        wilsonExpectation N L β (fun U => A U) * wilsonExpectation N L β (fun U => B U)) := by
  have e1 : (fun U => z * (A U - c) * (z * (B U - c))) =
      fun U => z ^ 2 * (A U * B U) + -(z ^ 2 * c) * A U + -(z ^ 2 * c) * B U + z ^ 2 * c ^ 2 := by
    funext U; ring
  have e2 : (fun U => z * (A U - c)) = fun U => z * A U + 0 * A U + 0 * A U + -(z * c) := by
    funext U; ring
  have e3 : (fun U => z * (B U - c)) = fun U => z * B U + 0 * B U + 0 * B U + -(z * c) := by
    funext U; ring
  rw [e1, e2, e3, wE_lin4 β _ _ _ _ (fun U => A U * B U) A B (hA.mul hB) hA hB,
    wE_lin4 β _ _ _ _ A A A hA hA hA, wE_lin4 β _ _ _ _ B B B hB hB hB]
  ring

end

theorem pair_injective {x y : Spacetime4D} (h : x ≠ y) :
    Function.Injective (![x, y] : Fin 2 → Spacetime4D) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

end V3Content

/-- The part of the continuum schedule data that the pair statement uses: a schedule `(L_k, a_k, β_k)`, lattice
observables with the affine Wilson density at `actionObs`, the geometric step bound for every `n`-point moment, and the
lower bound `c0` for the connected two-point function of `actionObs` at time `1`. The source structure
`ContinuumSchwingerData` has further fields (the limits of the schedule, the lattice Osterwalder–Schrader bounds,
clustering, the four-point bound); they are not fields here. -/
structure ContinuumSchwingerPairData (N : ℕ) where
  Obs : Type
  actionObs : Obs
  L_k : ℕ → ℕ
  a_k : ℕ → ℝ
  β_k : ℕ → ℝ
  L_pos : ∀ k, 0 < L_k k
  latObs : (k : ℕ) → Obs → LatticeSite (L_k k) → LatticeConfig N (L_k k) → ℝ
  z_k : ℕ → ℝ
  c_k : ℕ → ℝ
  actionObs_latObs : ∀ (k : ℕ) (y : LatticeSite (L_k k)) (U : LatticeConfig N (L_k k)),
    latObs k actionObs y U = z_k k * (localWilsonDensity N (L_k k) U y - c_k k)
  r_step : ℝ
  dyadic_step_bound : ∀ (n : ℕ) (ops : Fin n → Obs) (xs : Fin n → Spacetime4D), Function.Injective xs →
    ∃ (D_cfg : ℝ) (k₀ : ℕ), 0 ≤ D_cfg ∧ ∀ (k : ℕ), k₀ ≤ k →
      let S := fun j => wilsonSchwingerApprox N (L_k j) (L_pos j) (a_k j) (β_k j) (latObs j) n ops xs
      |S (k + 1) - S k| ≤ D_cfg * r_step ^ k
  c0 : ℝ
  lat_pair_actionObs : ∀ᶠ k in Filter.atTop, c0 ≤ connectedTwoPoint
    (wilsonSchwingerApprox N (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k)) actionObs 1

end YMSpec
