import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkIntegrate

/-!
# Osterwalder–Seiler Site Reflection Symmetry (`YMCentre.Reflection.Symmetry`)

Stage T6-3 (`[UNREFEREED — solo-driver mode]`, seam `O-CONT`, `clay_complete = false`, `0` Clay seams `PROVED`):
Euclidean site time reflection `siteReflectSite` / `siteReflectConfig` on `StatementsV3`, proving
involutivity, `latticeHaar` invariance (`measurePreserving_siteReflectConfig`), and exact reflection
invariance of `wilsonAction`, `wilsonPartitionFunction`, and `wilsonExpectation`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Reflection

open StatementsV3 MeasureTheory YMIRBasin.ConcreteLink

/-! ## 1. Partition Function Positivity and Constant Expectation -/

theorem wilsonPartitionFunction_pos (N L : ℕ) [NeZero L] (β : ℝ) :
    0 < StatementsV3.wilsonPartitionFunction N L β :=
  StatementsV3.wilsonPartitionFunction_pos N L β

theorem wilsonExpectation_const (N L : ℕ) [NeZero L] (β c : ℝ) :
    StatementsV3.wilsonExpectation N L β (fun _ => c) = c :=
  StatementsV3.wilsonExpectation_const N L β c

/-! ## 2. Euclidean Site Reflection on `(ℤ / Lℤ)^4` -/

/-- Euclidean site time reflection `(x_0, x_1, x_2, x_3) ↦ (-x_0, x_1, x_2, x_3)` on `(ℤ / Lℤ)^4`. -/
def siteReflectSite {L : ℕ} (x : LatticeSite L) : LatticeSite L :=
  Function.update x 0 (-x 0)

theorem siteReflectSite_zero {L : ℕ} (x : LatticeSite L) : siteReflectSite x 0 = -x 0 := by
  simp [siteReflectSite]

theorem siteReflectSite_of_ne {L : ℕ} (x : LatticeSite L) {μ : Fin 4} (hμ : μ ≠ 0) :
    siteReflectSite x μ = x μ := by
  simp [siteReflectSite, hμ]

theorem siteReflectSite_involutive {L : ℕ} : Function.Involutive (@siteReflectSite L) := by
  intro x; funext μ; unfold siteReflectSite
  by_cases hμ : μ = 0
  · subst hμ; rw [Function.update_self, Function.update_self, neg_neg]
  · rw [Function.update_of_ne hμ, Function.update_of_ne hμ]

theorem latticeShift_siteReflectSite_zero {L : ℕ} (x : LatticeSite L) :
    latticeShift (siteReflectSite (latticeShift x 0)) 0 = siteReflectSite x := by
  funext μ; unfold latticeShift siteReflectSite
  by_cases hμ : μ = 0
  · subst hμ; simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]; ring
  · simp only [Pi.add_apply, Function.update_of_ne hμ, Pi.single_eq_of_ne hμ, add_zero]

theorem siteReflectSite_latticeShift_zero_idem {L : ℕ} (x : LatticeSite L) :
    siteReflectSite (latticeShift (siteReflectSite (latticeShift x 0)) 0) = x := by
  rw [latticeShift_siteReflectSite_zero, siteReflectSite_involutive x]

theorem siteReflectSite_latticeShift_zero_involutive {L : ℕ} :
    Function.Involutive (fun x : LatticeSite L => siteReflectSite (latticeShift x 0)) :=
  siteReflectSite_latticeShift_zero_idem

theorem siteReflectSite_latticeShift_of_ne {L : ℕ} (x : LatticeSite L) {ν : Fin 4} (hν : ν ≠ 0) :
    siteReflectSite (latticeShift x ν) = latticeShift (siteReflectSite x) ν := by
  funext μ; unfold latticeShift siteReflectSite
  by_cases hμ : μ = 0
  · subst hμ
    have h0ν : (0 : Fin 4) ≠ ν := hν.symm
    simp only [Function.update_self, Pi.add_apply, Pi.single_eq_of_ne h0ν, add_zero]
  · simp only [Function.update_of_ne hμ, Pi.add_apply]

/-! ## 3. Link Configuration Reflection and Haar Measure Invariance -/

/-- Osterwalder–Seiler Euclidean site reflection of an `SU(N)` link configuration on `(ℤ / Lℤ)^4`. -/
def siteReflectConfig {N L : ℕ} (U : LatticeConfig N L) : LatticeConfig N L :=
  fun x μ => if μ = 0 then (U (siteReflectSite (latticeShift x 0)) 0)⁻¹ else U (siteReflectSite x) μ

theorem siteReflectConfig_zero {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) :
    siteReflectConfig U x 0 = (U (siteReflectSite (latticeShift x 0)) 0)⁻¹ := rfl

theorem siteReflectConfig_of_ne {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L)
    {μ : Fin 4} (hμ : μ ≠ 0) : siteReflectConfig U x μ = U (siteReflectSite x) μ :=
  if_neg hμ

theorem siteReflectConfig_involutive {N L : ℕ} : Function.Involutive (@siteReflectConfig N L) := by
  intro U; funext x μ; unfold siteReflectConfig
  by_cases hμ : μ = 0
  · subst hμ; rw [if_pos rfl, if_pos rfl, siteReflectSite_latticeShift_zero_idem x, inv_inv]
  · rw [if_neg hμ, if_neg hμ, siteReflectSite_involutive x]

/-- Underlying link involution on `Link L = LatticeSite L × Fin 4`. -/
def siteReflectLink {L : ℕ} (e : Link L) : Link L :=
  if e.2 = 0 then (siteReflectSite (latticeShift e.1 0), 0) else (siteReflectSite e.1, e.2)

theorem siteReflectLink_snd {L : ℕ} (e : Link L) : (siteReflectLink e).2 = e.2 := by
  unfold siteReflectLink; by_cases h0 : e.2 = 0
  · rw [if_pos h0, h0]
  · rw [if_neg h0]

theorem siteReflectLink_involutive {L : ℕ} : Function.Involutive (@siteReflectLink L) := by
  rintro ⟨x, μ⟩; unfold siteReflectLink
  by_cases hμ : μ = 0
  · subst hμ; rw [if_pos rfl, if_pos rfl, siteReflectSite_latticeShift_zero_idem x]
  · rw [if_neg hμ, if_neg hμ, siteReflectSite_involutive x]

def flatReflect (N L : ℕ) (W : Link L → SUN N) : Link L → SUN N :=
  fun e => if e.2 = 0 then (W (siteReflectLink e))⁻¹ else W (siteReflectLink e)

theorem measurePreserving_flatReflect (N L : ℕ) [NeZero L] :
    MeasurePreserving (flatReflect N L) (flatHaar N L) (flatHaar N L) := by
  have hm : Measurable (flatReflect N L) := by
    rw [measurable_pi_iff]; intro e; unfold flatReflect
    by_cases h0 : e.2 = 0
    · simp only [if_pos h0]; exact measurable_inv.comp (measurable_pi_apply (siteReflectLink e))
    · simp only [if_neg h0]; exact measurable_pi_apply (siteReflectLink e)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let s' : Link L → Set (SUN N) :=
    fun e => if e.2 = 0 then Inv.inv ⁻¹' s (siteReflectLink e) else s (siteReflectLink e)
  have hpre : flatReflect N L ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext W; simp only [Set.mem_preimage, Set.mem_univ_pi]; constructor
    · intro h e
      have he := h (siteReflectLink e); unfold flatReflect at he
      rw [siteReflectLink_snd e, siteReflectLink_involutive e] at he; dsimp only [s']
      by_cases h0 : e.2 = 0
      · rw [if_pos h0] at he ⊢; exact he
      · rw [if_neg h0] at he ⊢; exact he
    · intro h d
      have hd := h (siteReflectLink d); dsimp only [s'] at hd; unfold flatReflect
      by_cases h0 : d.2 = 0
      · rw [if_pos ((siteReflectLink_snd d).trans h0), siteReflectLink_involutive d] at hd
        rw [if_pos h0]; exact hd
      · rw [if_neg (fun (hc : (siteReflectLink d).2 = 0) =>
            h0 ((siteReflectLink_snd d).symm.trans hc)),
          siteReflectLink_involutive d] at hd
        rw [if_neg h0]; exact hd
  rw [hpre, flatHaar, Measure.pi_pi]
  refine Fintype.prod_bijective siteReflectLink siteReflectLink_involutive.bijective _ _ fun e => ?_
  dsimp only [s']; by_cases h0 : e.2 = 0
  · rw [if_pos h0, ← Measure.map_apply measurable_inv (hs (siteReflectLink e)), ← Measure.inv_def,
      sunHaar_inv N]
  · rw [if_neg h0]

theorem siteReflectConfig_eq_uncurry (N L : ℕ) :
    (@siteReflectConfig N L) = (uncurryEquiv N L).symm ∘ flatReflect N L ∘ uncurryEquiv N L := by
  funext U x μ
  rw [Function.comp_apply, Function.comp_apply, uncurryEquiv_symm_apply, uncurryEquiv_apply]
  change siteReflectConfig U x μ = flatReflect N L (Function.uncurry U) (x, μ)
  unfold siteReflectConfig flatReflect siteReflectLink Function.uncurry; dsimp only
  by_cases hμ : μ = 0
  · subst hμ; rfl
  · simp only [if_neg hμ]

theorem measurePreserving_siteReflectConfig (N L : ℕ) [NeZero L] :
    MeasurePreserving (@siteReflectConfig N L) (latticeHaar N L) (latticeHaar N L) := by
  rw [siteReflectConfig_eq_uncurry N L]
  have he := measurePreserving_uncurry N L
  exact (MeasurePreserving.symm (uncurryEquiv N L) he).comp
    ((measurePreserving_flatReflect N L).comp he)

/-! ## 4. Wilson Action, Partition Function, and Expectation Reflection Invariance -/

theorem re_trace_inv_SUN {N : ℕ} (P : SUN N) :
    (Matrix.trace ((P⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)).re =
      (Matrix.trace (P : Matrix (Fin N) (Fin N) ℂ)).re :=
  (congrArg Complex.re (Matrix.trace_conjTranspose (P : Matrix (Fin N) (Fin N) ℂ))).trans
    (Complex.conj_re _)

theorem plaquetteHolonomy_siteReflect_spatial {N L : ℕ} (U : LatticeConfig N L)
    (x : LatticeSite L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    plaquetteHolonomy (siteReflectConfig U) x μ ν =
      plaquetteHolonomy U (siteReflectSite x) μ ν := by
  unfold plaquetteHolonomy siteReflectConfig
  simp only [if_neg hμ, if_neg hν, siteReflectSite_latticeShift_of_ne x hμ,
    siteReflectSite_latticeShift_of_ne x hν]

theorem plaquetteHolonomy_siteReflect_zero {N L : ℕ} (U : LatticeConfig N L)
    (x : LatticeSite L) {ν : Fin 4} (hν : ν ≠ 0) :
    plaquetteHolonomy (siteReflectConfig U) x 0 ν =
      (U (siteReflectSite (latticeShift x 0)) 0)⁻¹ *
        (plaquetteHolonomy U (siteReflectSite (latticeShift x 0)) 0 ν)⁻¹ *
        ((U (siteReflectSite (latticeShift x 0)) 0)⁻¹)⁻¹ := by
  have hcomm : latticeShift (latticeShift x ν) 0 = latticeShift (latticeShift x 0) ν :=
    add_right_comm x _ _
  have hshift1 : siteReflectSite (latticeShift (latticeShift x ν) 0) =
      latticeShift (siteReflectSite (latticeShift x 0)) ν := by
    rw [hcomm, siteReflectSite_latticeShift_of_ne (latticeShift x 0) hν]
  have hshift0 : siteReflectSite x = latticeShift (siteReflectSite (latticeShift x 0)) 0 :=
    (latticeShift_siteReflectSite_zero x).symm
  unfold plaquetteHolonomy siteReflectConfig
  rw [if_pos rfl, if_neg hν, if_pos rfl, if_neg hν, hshift1, hshift0]
  group

theorem wilsonAction_siteReflect (N L : ℕ) [NeZero L] (β : ℝ) (U : LatticeConfig N L) :
    wilsonAction N L β (siteReflectConfig U) = wilsonAction N L β U := by
  unfold wilsonAction localWilsonDensity
  refine congrArg (β * ·) ?_
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ = 0
  · subst hμ
    refine Fintype.sum_bijective (fun x : LatticeSite L => siteReflectSite (latticeShift x 0))
      siteReflectSite_latticeShift_zero_involutive.bijective _ _ fun x =>
      Finset.sum_congr rfl fun ν hν => ?_
    rw [plaquetteHolonomy_siteReflect_zero U x (ne_of_gt (Finset.mem_filter.mp hν).2),
      trace_conj_SUN, re_trace_inv_SUN]
  · refine Fintype.sum_bijective (@siteReflectSite L) siteReflectSite_involutive.bijective _ _
      fun x => Finset.sum_congr rfl fun ν hν => ?_
    have hlt : μ < ν := (Finset.mem_filter.mp hν).2
    have hν0 : ν ≠ 0 := fun h0 => by subst h0; exact Nat.not_lt_zero μ.val hlt
    rw [plaquetteHolonomy_siteReflect_spatial U x hμ hν0]

def siteReflectEquiv (N L : ℕ) [NeZero L] : LatticeConfig N L ≃ᵐ LatticeConfig N L where
  toFun := siteReflectConfig
  invFun := siteReflectConfig
  left_inv := siteReflectConfig_involutive
  right_inv := siteReflectConfig_involutive
  measurable_toFun := (measurePreserving_siteReflectConfig N L).measurable
  measurable_invFun := (measurePreserving_siteReflectConfig N L).measurable

theorem siteReflectEquiv_apply (N L : ℕ) [NeZero L] (U : LatticeConfig N L) :
    siteReflectEquiv N L U = siteReflectConfig U := rfl

theorem wilsonPartitionFunction_siteReflect (N L : ℕ) [NeZero L] (β : ℝ) :
    (∫ U, Real.exp (-wilsonAction N L β (siteReflectConfig U)) ∂(latticeHaar N L)) =
      StatementsV3.wilsonPartitionFunction N L β := by
  unfold StatementsV3.wilsonPartitionFunction; simp_rw [wilsonAction_siteReflect]

theorem wilsonExpectation_siteReflect (N L : ℕ) [NeZero L] (β : ℝ) (F : LatticeConfig N L → ℝ) :
    StatementsV3.wilsonExpectation N L β (fun U => F (siteReflectConfig U)) =
      StatementsV3.wilsonExpectation N L β F := by
  unfold StatementsV3.wilsonExpectation; congr 1
  have key := (measurePreserving_siteReflectConfig N L).integral_comp'
    (f := siteReflectEquiv N L) (fun V => F V * Real.exp (-wilsonAction N L β V))
  simp only [siteReflectEquiv_apply, wilsonAction_siteReflect] at key; exact key

end YMCentre.Reflection
