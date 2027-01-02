import Vendor.Whole.Jan02.NightMatter.ColourActs
import Mathlib.Analysis.Calculus.VectorField

/-!
# The Killing fields of colour on the hole with three equal spins close as `su(3)`

Tom's §8.1.2: the colour group from the octonions and the `SU(3)` of an eight-dimensional hole with three equal spins are one.

**What the tree had**, used by name. Each derivation of the octonions that kills `e₇` is a Killing field of the Myers–Perry hole, and only 0 gives the field zero (`RH.NightMatter.ColourActs.colour_acts`). These derivations are `su(3)`, of dimension 8 (`RH.ThesisCh8.Sept.stab_eq_su3`, `finrank_su3Q`). How two of the fields combine was not there.

The commutator of two vector fields is `[X, Y] = DY(X) − DX(Y)` (Mathlib's `VectorField.lieBracket`).

* **`stab_closes`**: for `A`, `B` in the colour algebra `AB − BA` is in it.
* `linear_bracket`: the fields `q ↦ A q`, `q ↦ B q` have the commutator `q ↦ −(AB − BA) q`.
* **`carried_bracket`**: a change of coordinates carries the commutator of two fields to the commutator of the carried fields.
* **`colour_closes`**: near every point of the hole's domain the eight-dimensional family of Killing fields `F(A)`, the field that is `q ↦ −A q` in the Cartesian coordinates, has `[F(A), F(B)] = F(AB − BA)`, and `F(A) = 0` only for `A = 0`. So they are `su(3)`, with the octonions' own product.

**The sign.** The field of `q ↦ A q` itself has the commutator `−(AB − BA)`; so it is `A ↦ −A q` that keeps the order. This is the usual sign between a group that acts on the left and its fields.

**What it teaches.** The octonions' rule for which two gluons make a third is the rule by which the symmetries of this hole combine.

**What it is not.** The structure constants in a chosen basis are not written. That these are all of the hole's Killing fields is not proved, and no global action of the group is built.

**Triviality check.** The commutator of two linear fields, carried through Mathlib's `pullback_lieBracket`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.ColourCloses

open Matrix Topology VectorField RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.MyersPerryVacuum RH.NightMatter.ColourActs RH.ThesisCh8.Sept

/-- **The colour algebra is closed.** -/
theorem stab_closes {A B : Matrix (Fin 8) (Fin 8) ℚ} (hA : A ∈ stab) (hB : B ∈ stab) : A * B - B * A ∈ stab := by
  rw [stab_eq_su3] at hA hB ⊢
  obtain ⟨a0, a7, as, aJ, -⟩ := hA
  obtain ⟨b0, b7, bs, bJ, -⟩ := hB
  have at' : Aᵀ = -A := by ext i j; rw [transpose_apply, Matrix.neg_apply]; linarith [as i j]
  have bt' : Bᵀ = -B := by ext i j; rw [transpose_apply, Matrix.neg_apply]; linarith [bs i j]
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, a0, b0]
  · simp [Matrix.mul_apply, a7, b7]
  · have h : (A * B - B * A)ᵀ = -(A * B - B * A) := by rw [transpose_sub, transpose_mul, transpose_mul, at', bt']; noncomm_ring
    have h2 := congrFun (congrFun h j) i
    rw [transpose_apply, Matrix.neg_apply] at h2
    linarith
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, bJ, ← Matrix.mul_assoc, aJ, Matrix.mul_assoc, Matrix.mul_assoc B, aJ, ← Matrix.mul_assoc B, bJ, Matrix.mul_assoc Jm]
  · rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← aJ, Matrix.mul_assoc A, trace_mul_comm A, Matrix.mul_assoc Jm, sub_self]

section General

variable {m : ℕ}

theorem linear_fderiv (A : Matrix (Fin m) (Fin m) ℝ) (q v : Coord m) : DifferentiableAt ℝ (fun q : Coord m => A *ᵥ q) q ∧ fderiv ℝ (fun q : Coord m => A *ᵥ q) q v = A *ᵥ v := by
  have h : HasFDerivAt (fun q : Coord m => A *ᵥ q) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) q := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).hasFDerivAt
  exact ⟨h.differentiableAt, by rw [h.fderiv]; rfl⟩

/-- **The commutator of two linear fields.** -/
theorem linear_bracket (A B : Matrix (Fin m) (Fin m) ℝ) (q : Coord m) : lieBracket ℝ (fun q : Coord m => A *ᵥ q) (fun q => B *ᵥ q) q = -((A * B - B * A) *ᵥ q) := by
  rw [lieBracket, (linear_fderiv B q _).2, (linear_fderiv A q _).2, mulVec_mulVec, mulVec_mulVec, sub_mulVec, neg_sub]

variable {φ ψ : Coord m → Coord m} {U V : Set (Coord m)}

/-- A carried field is Mathlib's pullback of the field. -/
theorem carried (h : CoordChange φ ψ U V) (ξ : Coord m → Coord m) {p : Coord m} (hp : p ∈ U) : pushforward ψ φ ξ p = VectorField.pullback ℝ φ ξ p := by
  have hd := (h.contDiffAt hp).differentiableAt (by norm_num)
  have hJ : ∀ v, fderiv ℝ φ p v = jacobian φ p *ᵥ v := fun v => by
    rw [fderiv_vec]
    funext i
    simp only [fderiv_single φ hd, coordPartial, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have m1 := h.jacobian_mul hp
  have m2 := mul_eq_one_comm.1 m1
  let e : Coord m ≃L[ℝ] Coord m := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => jacobian φ p *ᵥ v
      map_add' := fun _ _ => mulVec_add _ _ _
      map_smul' := fun _ _ => mulVec_smul _ _ _
      invFun := fun v => jacobian ψ (φ p) *ᵥ v
      left_inv := fun v => by show jacobian ψ (φ p) *ᵥ (jacobian φ p *ᵥ v) = v; rw [mulVec_mulVec, m1, one_mulVec]
      right_inv := fun v => by show jacobian φ p *ᵥ (jacobian ψ (φ p) *ᵥ v) = v; rw [mulVec_mulVec, m2, one_mulVec] }
  have he : fderiv ℝ φ p = (e : Coord m →L[ℝ] Coord m) := by ext1 v; exact hJ v
  rw [VectorField.pullback, he, ContinuousLinearMap.inverse_equiv]; rfl

/-- **A change of coordinates carries commutators to commutators.** -/
theorem carried_bracket (h : CoordChange φ ψ U V) {ξ η : Coord m → Coord m} {p : Coord m} (hp : p ∈ U) (hξ : DifferentiableAt ℝ ξ (φ p)) (hη : DifferentiableAt ℝ η (φ p)) :
    lieBracket ℝ (pushforward ψ φ ξ) (pushforward ψ φ η) p = pushforward ψ φ (lieBracket ℝ ξ η) p := by
  have e : ∀ ζ : Coord m → Coord m, pushforward ψ φ ζ =ᶠ[𝓝 p] VectorField.pullback ℝ φ ζ := fun ζ =>
    Filter.eventually_of_mem (h.isOpen_source.mem_nhds hp) fun q hq => carried h ζ hq
  rw [(e ξ).lieBracket_vectorField_eq (e η), carried h _ hp]
  exact (pullback_lieBracket (𝕜 := ℝ) (n := 3) (by simp [minSmoothness]; norm_num) (h.contDiffAt hp) hξ hη).symm

end General

/-- **The Killing fields of colour on the hole close as `su(3)`.** -/
theorem colour_closes (μ s : ℝ) (c : SphereChart 3) {p₀ : Coord (2 + (3 + 3))} (hp₀ : p₀ ∈ mpDomain μ (fun _ => s) c) :
    stab = su3Q ∧ Module.finrank ℚ stab = 8 ∧
      ∃ (F : Matrix (Fin 8) (Fin 8) ℚ → Coord (2 + (3 + 3)) → Coord (2 + (3 + 3))) (φ ψ : Coord (2 + (3 + 3)) → Coord (2 + (3 + 3))) (U V : Set (Coord (2 + (3 + 3)))),
        p₀ ∈ U ∧ CoordChange φ ψ U V ∧ (∀ A, F A = pushforward ψ φ fun q => -(onHole A *ᵥ q)) ∧
          (∀ A ∈ stab, IsKilling (mpMetric μ (fun _ => s) c) (F A) U ∧ ((∀ p ∈ U, F A p = 0) → A = 0)) ∧
            ∀ A ∈ stab, ∀ B ∈ stab, A * B - B * A ∈ stab ∧ ∀ p ∈ U, lieBracket ℝ (F A) (F B) p = F (A * B - B * A) p := by
  obtain ⟨φ, ψ, U, V, hp, h, H⟩ := colour_acts μ s c hp₀
  have neg1 : ∀ A : Matrix (Fin 8) (Fin 8) ℚ, onHole (-A) = -onHole A := fun A => by ext i j; simp [onHole]
  have hsub : ∀ A B : Matrix (Fin 8) (Fin 8) ℚ, onHole (A - B) = onHole A - onHole B := fun A B => by ext i j; simp [onHole]
  have e1 : ∀ A : Matrix (Fin 8) (Fin 8) ℚ, (fun q => -(onHole A *ᵥ q)) = fun q => onHole (-A) *ᵥ q := fun A => by funext q; rw [neg1, neg_mulVec]
  refine ⟨stab_eq_su3, finrank_stab, fun A => pushforward ψ φ fun q => -(onHole A *ᵥ q), φ, ψ, U, V, hp, h, fun _ => rfl, fun A hA => ?_, fun A hA B hB => ⟨stab_closes hA hB, fun p hpU => ?_⟩⟩
  · obtain ⟨k, f⟩ := H (-A) (stab.neg_mem hA)
    simp only [e1]
    exact ⟨k, fun z => neg_eq_zero.1 (f z)⟩
  · simp only [e1]
    rw [carried_bracket h hpU (linear_fderiv _ _ 0).1 (linear_fderiv _ _ 0).1]
    simp only [pushforward]
    congr 1
    rw [linear_bracket, ← neg_mulVec]
    congr 1
    rw [neg1, neg1, neg1, hsub, onHole_mul, onHole_mul]
    noncomm_ring

end RH.NightLight.ColourCloses

#print axioms RH.NightLight.ColourCloses.stab_closes
#print axioms RH.NightLight.ColourCloses.linear_bracket
#print axioms RH.NightLight.ColourCloses.carried_bracket
#print axioms RH.NightLight.ColourCloses.colour_closes
