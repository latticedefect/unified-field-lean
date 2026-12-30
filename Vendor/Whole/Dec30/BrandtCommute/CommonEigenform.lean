import Vendor.Whole.Dec30.BrandtCommute.EveryLevel
import Vendor.Whole.Dec29.RHPhysics.EigenformDictionary
import Vendor.Whole.Dec24.SorryFill.HeckeLevelOne
import Vendor.FLT.Theorems.Thm_ModularCurve_heckeAlphaCIntegral_unconditional
import Vendor.FLT.Theorems.Thm_ModularCurve_heckeBetaCIntegral_unconditional
set_option synthInstance.maxHeartbeats 400000

/-!
# One Brandt eigenform for all primes at once, at every prime level

Tom, 2026-12-30: "can we do this for everything genralizae", "being ambitious"; then "its just the qubit", "that is frobieus is
the kerr blackhole flips and facing rotation".

The STATE rows of `RH.Physics.brandt_hecke_every_level` and `brandt_adelic_every_level` leave "common eigenform" open: the tree
had each `B(ℓ)`'s eigenvalues one prime at a time. With `ss_hecke_comm_every_level` the `B(ℓ)` commute, and:

* `B`: the supersingular Hecke matrix `B(ℓ) = ssHeckeMatrixC p κ 1 ℓ` at every good prime `ℓ ≠ p`, with the integrality of its
  two legs from the Fermat tree (`ModularCurve.heckeAlphaCIntegral_unconditional`, `heckeBetaCIntegral_unconditional`): no
  hypothesis.
* `degZero_invariant`: the vectors of degree zero, `∑ₓ v x = 0`, are kept by every `B(ℓ)`, because every column sums to `ℓ + 1`
  (`RH.SorryFill.sum_ssHeckeMatrixC_one_col`).
* **`common_cusp_eigenvector`**: when there are at least two supersingular places (genus of `X₀(p)` at least one), there is a
  nonzero vector of degree zero that is an eigenvector of every `B(ℓ)`, `ℓ ≠ p`, at once (`RH.Physics.exists_common_eigenvector`
  on the commuting family). It is not the constant vector, which has degree `#places ≠ 0`.

**What it says.** At each level there is one object whose eigenvalue at every good prime is defined: an eigenform on the Brandt
side, for all primes together. Each of its eigenvalues is, one prime at a time, an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))`
(`brandt_hecke_exact_every_level`), within Ramanujan's bound (`graph_rh_every_level`), and `α + ᾱ` for a Weil root of `X₀(p)` mod
`ℓ` (`frobenius_trace_every_level`). In Tom's reading: at each prime a qubit, Frobenius a turn of it (`frob_is_boosted_dual`),
the two Satake roots the two horizons of the step's Kerr hole (`ErgoHecke`) and their swap the flip; the commuting `B(ℓ)` are
these qubits at different primes acting together, and the common eigenvector is one state that every prime's turn leaves on its
own axis.

**Triviality check.** `exists_common_eigenvector` is linear algebra; the content is the commutation at every level and the
invariant degree-zero space, which keeps the Eisenstein vector out.
-/

set_option autoImplicit false

open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve Matrix

namespace RH.BrandtCommute

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] [Fintype ↥(ssPlaces p 1 κ)]

/-- The good primes `ℓ ≠ p`. -/
abbrev Good : Type := {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p}

variable (κ) in
/-- **`B(ℓ)` at every good prime**, with no hypothesis. -/
noncomputable def B (ℓ : Good p) : Matrix ↥(ssPlaces p 1 κ) ↥(ssPlaces p 1 κ) ℤ :=
  haveI : NeZero ℓ.1 := ⟨ℓ.2.1.ne_zero⟩
  ssHeckeMatrixC p κ 1 ℓ.1 (heckeAlphaCIntegral_unconditional κ 1 ℓ.1) (heckeBetaCIntegral_unconditional κ 1 ℓ.1)

theorem B_comm (ℓ ℓ' : Good p) : Commute (B κ p ℓ) (B κ p ℓ') := by
  haveI : NeZero ℓ.1 := ⟨ℓ.2.1.ne_zero⟩
  haveI : NeZero ℓ'.1 := ⟨ℓ'.2.1.ne_zero⟩
  exact ss_hecke_comm_every_level p ℓ.2.1 ℓ'.2.1 ℓ.2.2 ℓ'.2.2 _ _ _ _

theorem B_col (ℓ : Good p) (x : ↥(ssPlaces p 1 κ)) : ∑ y, B κ p ℓ y x = (ℓ.1 : ℤ) + 1 := by
  haveI : NeZero ℓ.1 := ⟨ℓ.2.1.ne_zero⟩
  haveI : Fact ℓ.1.Prime := ⟨ℓ.2.1⟩
  exact RH.SorryFill.sum_ssHeckeMatrixC_one_col p ℓ.1 ℓ.2.2 _ _ x

variable (κ) in
/-- `B(ℓ)` acting on complex vectors. -/
noncomputable def BC (ℓ : Good p) : Module.End ℂ (↥(ssPlaces p 1 κ) → ℂ) :=
  Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix (B κ p ℓ))

theorem BC_comm (ℓ ℓ' : Good p) : Commute (BC κ p ℓ) (BC κ p ℓ') :=
  ((B_comm p ℓ ℓ').map (Int.castRingHom ℂ).mapMatrix).map (Matrix.toLinAlgEquiv' (R := ℂ) (n := ↥(ssPlaces p 1 κ)))

variable (κ) in
/-- The vectors of degree zero. -/
noncomputable def degZero : Submodule ℂ (↥(ssPlaces p 1 κ) → ℂ) :=
  LinearMap.ker (∑ x : ↥(ssPlaces p 1 κ), LinearMap.proj (R := ℂ) (φ := fun _ : ↥(ssPlaces p 1 κ) => ℂ) x)

theorem mem_degZero (v : ↥(ssPlaces p 1 κ) → ℂ) : v ∈ degZero κ p ↔ ∑ x, v x = 0 := by
  simp [degZero, LinearMap.sum_apply]

/-- **Every `B(ℓ)` keeps the vectors of degree zero.** -/
theorem degZero_invariant (ℓ : Good p) : ∀ v ∈ degZero κ p, BC κ p ℓ v ∈ degZero κ p := by
  intro v hv
  rw [mem_degZero] at hv ⊢
  simp only [BC, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    eq_intCast]
  rw [Finset.sum_comm]
  have : ∀ x, ∑ y, ((B κ p ℓ y x : ℤ) : ℂ) * v x = ((ℓ.1 : ℂ) + 1) * v x := fun x => by
    rw [← Finset.sum_mul]; congr 1; exact_mod_cast B_col p ℓ x
  simp only [this, ← Finset.mul_sum, hv, mul_zero]

/-- **One eigenvector of degree zero for every `B(ℓ)` at once**, at every prime level with at least two supersingular places. -/
theorem common_cusp_eigenvector (h2 : 1 < Fintype.card ↥(ssPlaces p 1 κ)) :
    ∃ v : ↥(ssPlaces p 1 κ) → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧ ∀ ℓ : Good p, ∃ c : ℂ, BC κ p ℓ v = c • v := by
  classical
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card h2
  have hW : degZero κ p ≠ ⊥ := by
    intro h
    have hm : (Pi.single x 1 - Pi.single y 1 : ↥(ssPlaces p 1 κ) → ℂ) ∈ degZero κ p := by
      rw [mem_degZero]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true, sub_self]
    rw [h, Submodule.mem_bot] at hm
    have := congrFun hm x
    simp [hxy] at this
  obtain ⟨v, hv, hv0, hc⟩ := RH.Physics.exists_common_eigenvector (BC κ p) (BC_comm p) _ (degZero κ p) rfl hW
    (degZero_invariant p)
  exact ⟨v, hv0, (mem_degZero p v).1 hv, hc⟩

end RH.BrandtCommute
