import Vendor.Whole.Dec31.DistinctWaves.Sign
import Vendor.Whole.Dec31.DistinctWaves.Rational

/-!
# A form with trivial determinant: its representation, on constantterm/gln's theorems

Tom, 2026-12-31: "Start the waves".

* `LineClause`: copied by script from `github.com/constantterm/gln`, commit `2e2c0bfdd88e`, `Challenge.lean`: `Group.IsLine` (21093) and the first half of the field `line` of `Group.Group` (21178), which is a field of `LanglandsGroupLawsOverField Every L F` (21683) in `Param.OneGroup`, so it is about the same group `L` as `LanglandsTate`.
* **`chi_congr`**, strong multiplicity one: two isobaric sums with the same roots at almost every place have the same trace on `L`. It is in their clause `restriction` at `E = K`, since their base change is chosen by its roots at almost every place.
* `det_one`: if the roots have product one, the representation has determinant one. The lifts of the determinant and of the trivial representation are one form.
* `normalised_of_det`: then the form is normalised: the central line of `L` acts by scalars `c(t)` (Schur) and `c(t) = c(t/2)² = det = 1`.
* `sq_lift`: the square of the trace is the trace of a form.
* `traceId`: the trace identity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

section
open NumberField Filter RamanujanSelberg Matrix
open scoped Classical
namespace GeneralLinearForms.MainStatements₂

def logNorm (w : WeilReal) : ℝ := Real.log (‖w.1.val‖ ^ 2)

namespace Group

structure IsLine (L : Langlands) (pos : L.Z → ℝ) (real : ℝ → L.Z) : Prop where
  continuous : Continuous pos ∧ Continuous real
  hom : (∀ z z', pos (z * z') = pos z + pos z') ∧ ∀ t t', real (t + t') = real t * real t'
  central (t z) : Commute (real t) z
  onLine (t) : pos (real t) = t ∧ L.gal (real t) = 1
  fin (p : ℕ) [Fact p.Prime] (g) : pos (L.fin p g) = g.1.val.2.toAdd * Real.log p
  inf (w) : pos (L.inf w) = logNorm w

end Group
end GeneralLinearForms.MainStatements₂

open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Group

/-- **The central line of `L`**: a form is normalised exactly when the line acts trivially in its representation. -/
def LineClause (L : Langlands) : Prop := ∃ pos real, IsLine L pos real ∧ ∀ (F : Type) [Field F] [NumberField F] (ε : F →+* Qbar) (π : CuspidalRep F) (ρ : UnitaryRep (L.sub ε) π.n), L.IsParameter ε {π} ρ →
  (Normalised π ↔ ∀ (z : L.sub ε) t, z.val = real t → ρ z = 1)

end
end RH.GLnGalois

namespace RH.DistinctWaves

open NumberField IsDedekindDomain Filter Topology Matrix
open RH.GLnGalois RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Group (Normalised IsFrobenius)
open RH.SU3Form

variable {K : Type} [Field K] [NumberField K] {L : Langlands} {ε : K →+* Qbar}

/-! ## 1. Strong multiplicity one -/

theorem ofRoots_congr {a b : Pl K → Multiset ℂ} (h : a =ᶠ[cofinite] b) : ofRoots a = ofRoots b := by
  unfold ofRoots
  exact congrArg Classical.epsilon (funext fun P => propext ⟨fun h1 => h1.trans h, fun h1 => h1.trans h.symm⟩)

/-- **Strong multiplicity one**: the roots at almost every place determine the trace on `L`. -/
theorem chi_congr (hR : ReciprocityClauses L K ε) {P Q : Isobaric K} (h : P.roots =ᶠ[cofinite] Q.roots) {z : L.Z} (hz : z ∈ L.sub ε) : L.χ ε P z = L.χ ε Q z := by
  have e : baseChange K P = baseChange K Q := ofRoots_congr (by
    filter_upwards [h] with w hw
    have e1 : ∀ u : Pl K, u = w → (P.roots u).map (· ^ w.asIdeal.inertiaDeg (𝓞 K)) = (Q.roots u).map (· ^ w.asIdeal.inertiaDeg (𝓞 K)) := fun u hu => by rw [hu, hw]
    exact e1 _ (HeightOneSpectrum.ext (Ideal.ext fun x => Iff.rfl)))
  have h1 := hR.restriction K ε P z hz
  have h2 := hR.restriction K ε Q z hz
  rw [Algebra.algebraMap_self, RingHom.comp_id] at h1 h2
  rw [← h1, ← h2, e]

/-! ## 2. The determinant -/

/-- The determinant, on one factor. -/
def detRep (π : CuspidalRep K) : UnitaryRep (Compact fun _ : Fin 1 => π) 1 where
  toFun U := ⟨!![(U 0).val.det], by
    have h : (U 0).val.det * star (U 0).val.det = 1 := by
      have := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.1 (U 0).2)
      rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at this
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [Matrix.mul_apply, Matrix.star_apply] using h⟩
  map_one' := Subtype.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show (1 : Matrix (Fin π.n) (Fin π.n) ℂ).det = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    rw [Matrix.det_one, Matrix.one_apply_eq])
  map_mul' U V := Subtype.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show ((U 0).val * (V 0).val).det = (!![(U 0).val.det] * !![(V 0).val.det] : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    rw [Matrix.det_mul]; simp [Matrix.mul_apply])
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact (continuous_subtype_val.comp (continuous_apply (0 : Fin 1))).matrix_det

theorem detRep_trace (π : CuspidalRep K) (U : Compact fun _ : Fin 1 => π) : (detRep π U).val.trace = (U 0).val.det := by
  show (!![(U 0).val.det] : Matrix (Fin 1) (Fin 1) ℂ).trace = _
  simp [Matrix.trace]

def oneRep (π : CuspidalRep K) : UnitaryRep (Compact fun _ : Fin 1 => π) 1 := ⟨1, continuous_const⟩

theorem prod_eigenvalues {d : ℕ} (U : ComplexUnitaryGroup₂ d) : (unitaryMatrixEigenvalues U).prod = U.val.det := (Matrix.det_eq_prod_roots_charpoly _).symm

/-- **Roots of product one give determinant one.** -/
theorem det_one (hF : Functoriality) (hR : ReciprocityClauses L K ε) {π : CuspidalRep K} {d : ℕ} (hd : π.n = d) {ρ : UnitaryRep (L.sub ε) d} (hP : L.IsParameter ε {π} ρ) (h1 : ∀ v, π.conductor v = 0 → (π.roots v).prod = 1) (z : L.sub ε) :
    (ρ z).val.det = 1 := by
  subst hd
  obtain ⟨P, hlift, -⟩ := hF.lift K 1 1 (fun _ => π) (detRep π)
  have hlift' : IsLift (fun _ : Fin 1 => π) (oneRep π) P := fun v U hU => by
    have h2 := hU 0
    have h3 : detRep π U = oneRep π U := one_ext (by
      rw [detRep_trace, ← prod_eigenvalues, ← h2.2, roots_single, h1 v (by simpa [Isobaric.conductor] using h2.1)]
      exact trace_one_one.symm)
    rw [← h3]; exact hlift v U hU
  have a1 := hR.lift 1 1 (fun _ => π) (detRep π) P (fun _ => ρ) hlift (fun _ => hP) z
  have a2 := hR.lift 1 1 (fun _ => π) (oneRep π) P (fun _ => ρ) hlift' (fun _ => hP) z
  rw [detRep_trace] at a1
  rw [← a1, a2]; exact trace_one_one

/-! ## 3. The square of the trace -/

/-- `U ⊗ U`. -/
def sqRep (π : CuspidalRep K) : UnitaryRep (Compact fun _ : Fin 1 => π) (π.n * π.n) where
  toFun U := ⟨Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (Matrix.kroneckerMap (· * ·) (U 0).val (U 0).val), by
    rw [Matrix.mem_unitaryGroup_iff]
    have h := Matrix.mem_unitaryGroup_iff.1 (Matrix.kronecker_mem_unitary (U 0).2 (U 0).2)
    have e : star (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (Matrix.kroneckerMap (· * ·) (U 0).val (U 0).val)) = Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (star (Matrix.kroneckerMap (· * ·) (U 0).val (U 0).val)) := rfl
    rw [e, ← map_mul, h, map_one]⟩
  map_one' := Subtype.ext (by
    show Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin π.n) (Fin π.n) ℂ) (1 : Matrix (Fin π.n) (Fin π.n) ℂ)) = 1
    rw [Matrix.one_kronecker_one, map_one])
  map_mul' U V := Subtype.ext (by
    show Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (Matrix.kroneckerMap (· * ·) ((U 0).val * (V 0).val) ((U 0).val * (V 0).val)) = _ * _
    rw [Matrix.mul_kronecker_mul, map_mul])
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    have h0 : Continuous fun U : Fin 1 → ComplexUnitaryGroup₂ π.n => (U 0).val := continuous_subtype_val.comp (continuous_apply 0)
    have h : ∀ a b, Continuous fun U : Fin 1 → ComplexUnitaryGroup₂ π.n => (U 0).val a b := fun a b => (continuous_apply b).comp ((continuous_apply a).comp h0)
    exact (h _ _).mul (h _ _)

theorem sqRep_trace (π : CuspidalRep K) (U : Compact fun _ : Fin 1 => π) : (sqRep π U).val.trace = (U 0).val.trace ^ 2 := by
  show (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) (U 0).val (U 0).val)).trace = _
  rw [sq]
  exact (Equiv.sum_comp finProdFinEquiv.symm fun x => (Matrix.kroneckerMap (· * ·) (U 0).val (U 0).val) x x).trans (Matrix.trace_kronecker _ _)

/-- **The square of the trace is the trace of a form**, with roots the products of two roots. -/
theorem sq_lift (hF : Functoriality) (hR : ReciprocityClauses L K ε) {π : CuspidalRep K} {d : ℕ} (hd : π.n = d) {ρ : UnitaryRep (L.sub ε) d} (hP : L.IsParameter ε {π} ρ) :
    ∃ P : Isobaric K, (∀ z : L.sub ε, L.χ ε P z = (ρ z).val.trace ^ 2) ∧ ∀ v, π.conductor v = 0 → (∃ U : ComplexUnitaryGroup₂ d, unitaryMatrixEigenvalues U = π.roots v) → ∀ j, powerSum j (P.roots v) = powerSum j (π.roots v) ^ 2 := by
  subst hd
  obtain ⟨P, hlift, -⟩ := hF.lift K 1 _ (fun _ => π) (sqRep π)
  refine ⟨P, fun z => ?_, fun v hv ⟨U, hU⟩ j => ?_⟩
  · rw [hR.lift 1 _ (fun _ => π) (sqRep π) P (fun _ => ρ) hlift (fun _ => hP) z, sqRep_trace]
  · have h1 := (hlift v (fun _ => U) fun _ => ⟨by simp [Isobaric.conductor, hv], by rw [roots_single, hU]⟩).2
    rw [h1, powerSum_eigenvalues, ← map_pow, sqRep_trace, ← hU, powerSum_eigenvalues]; rfl

/-! ## 4. The central line -/

/-- Schur: a unitary matrix that commutes with a simple representation is a scalar. -/
theorem schur {Γ : Type} {d : ℕ} {r : Γ → Matrix (Fin d) (Fin d) ℂ} (hs : Simple r) {T : Matrix (Fin d) (Fin d) ℂ} (h : ∀ g, r g * T = T * r g) : ∃ c : ℂ, T = c • 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hs.1⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' T)
  refine ⟨c, ?_⟩
  have h1 : Module.End.eigenspace (Matrix.toLin' T) c = ⊤ := (hs.2 _ fun g x hx => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx ⊢
    rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]).resolve_left hc
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  have h2 : x ∈ Module.End.eigenspace (Matrix.toLin' T) c := h1 ▸ Submodule.mem_top
  rw [Module.End.mem_eigenspace_iff.1 h2, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **A form on `GL₂` of determinant one is normalised.** -/
theorem normalised_of_det (hl : LineClause L) {π : CuspidalRep K} (hd : π.n = 2) {ρ : UnitaryRep (L.sub ε) 2} (hP : L.IsParameter ε {π} ρ) (hs : Simple fun z => (ρ z).val) (hdet : ∀ z, (ρ z).val.det = 1) : Normalised π := by
  obtain ⟨pos, real, hL, h⟩ := hl
  have key : ∀ {d : ℕ} (hd' : π.n = d) (r : UnitaryRep (L.sub ε) d), L.IsParameter ε {π} r → (∀ (z : L.sub ε) t, z.val = real t → r z = 1) → Normalised π := by
    intro d hd' r hr h1
    subst hd'; exact (h K ε π r hr).2 h1
  refine key hd ρ hP fun z t hz => ?_
  have hmem : real (t / 2) ∈ L.sub ε := by
    rw [Langlands.sub, Subgroup.mem_comap, Subgroup.mem_iInf]
    intro a
    rw [MulAction.mem_stabilizer_iff]
    show L.gal (real (t / 2)) (ε a) = ε a
    rw [(hL.onLine _).2]; rfl
  set y : L.sub ε := ⟨_, hmem⟩ with hy
  have hz' : z = y * y := Subtype.ext (by
    rw [hz]; show _ = real (t / 2) * real (t / 2)
    rw [← hL.hom.2, add_halves])
  obtain ⟨c, hc⟩ := schur hs (T := (ρ y).val) fun g => by
    have e : g * y = y * g := Subtype.ext (hL.central (t / 2) g.val).symm.eq
    exact congrArg Subtype.val ((map_mul ρ g y).symm.trans ((congrArg ρ e).trans (map_mul ρ y g)))
  have h2 : c ^ 2 = 1 := by
    have := hdet y
    rwa [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
  refine Subtype.ext ?_
  rw [hz', map_mul]
  show (ρ y).val * (ρ y).val = 1
  rw [hc, smul_mul_smul_comm, one_mul, ← sq, h2, one_smul]

/-! ## 5. The trace identity -/

theorem traceId {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : UnitaryRep Γ 2} (hdet : ∀ z, (ρ z).val.det = 1) : TraceId fun z => (ρ z).val.trace := fun x y => by
  have h1 : (ρ y⁻¹).val = (ρ y).val.adjugate := by
    have h2 : (ρ y⁻¹).val * (ρ y).val = 1 := by
      have := congrArg (fun z => (ρ z).val) (inv_mul_cancel y)
      simp only [map_mul, map_one] at this; exact this
    calc (ρ y⁻¹).val = (ρ y⁻¹).val * ((ρ y).val * (ρ y).val.adjugate) := by rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, h2, one_mul]
  show (ρ (x * y)).val.trace + (ρ (x * y⁻¹)).val.trace = _
  rw [map_mul, map_mul]
  show ((ρ x).val * (ρ y).val).trace + ((ρ x).val * (ρ y⁻¹).val).trace = _
  rw [h1, Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem continuous_trace {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ} (ρ : UnitaryRep Γ d) : Continuous fun z => (ρ z).val.trace := (continuous_subtype_val.comp ρ.continuous).matrix_trace

end RH.DistinctWaves

end

#print axioms RH.DistinctWaves.chi_congr
#print axioms RH.DistinctWaves.normalised_of_det
#print axioms RH.DistinctWaves.sq_lift
