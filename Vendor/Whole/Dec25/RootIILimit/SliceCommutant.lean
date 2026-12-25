import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Complex.Basic

/-!
# An operator determined by a family is approximated by the family, together with its adjoint

`a : J → (H →L[ℂ] H)` is a family of bounded operators of a Hilbert space, closed under products, with the identity, and `b j` the adjoint of `a j`, also in the family. `t` is an
operator with adjoint `t'` such that every bounded operator that commutes with the whole family commutes with `t`.

* `mem_closure_amp`: for vectors `x_1, …, x_k` the vector `(t x_1, …, t x_k)` is in the closed span of the `(a_j x_1, …, a_j x_k)` (von Neumann).
* **`approx_with_adjoint`**: for any `x`, `y`, `η > 0` one finite combination has `‖∑ c_j a_j x − t x‖ ≤ η` and `‖∑ conj c_j b_j y − t' y‖ ≤ η`.

Nothing in it speaks of gravity. Mathlib has the definition of a von Neumann algebra and not the double commutant theorem; no other version was found in the tree. New: both statements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set

open scoped InnerProductSpace ComplexConjugate

section amp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι]

/-- The operator `a` in every coordinate. -/
def amp (a : H →L[ℂ] H) : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => a ∘L ContinuousLinearMap.proj i) ∘L (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).toContinuousLinearMap

theorem amp_apply (a : H →L[ℂ] H) (x : PiLp 2 (fun _ : ι => H)) (i : ι) : amp a x i = a (x i) := rfl

/-- The vector `y` in the coordinate `j`. -/
def coordIn [DecidableEq ι] (j : ι) : H →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.single ℂ (fun _ : ι => H) j

theorem coordIn_apply [DecidableEq ι] (j i : ι) (y : H) : coordIn j y i = if i = j then y else 0 := by
  show (Pi.single j y : ι → H) i = _
  rw [Pi.single_apply]

/-- The coordinate `i`. -/
def coordOut (i : ι) : PiLp 2 (fun _ : ι => H) →L[ℂ] H :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => H) i ∘L (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).toContinuousLinearMap

theorem coordOut_apply (i : ι) (x : PiLp 2 (fun _ : ι => H)) : coordOut i x = x i := rfl

theorem sum_coordIn [DecidableEq ι] (x : PiLp 2 (fun _ : ι => H)) : ∑ j, coordIn j (x j) = x := by
  ext i
  have : (∑ j, coordIn j (x j)) i = ∑ j, coordIn j (x j) i := by
    rw [← coordOut_apply, map_sum]; rfl
  rw [this]
  simp [coordIn_apply]

variable [CompleteSpace H] {J : Type*} {a b : J → H →L[ℂ] H}

/-- **An operator that commutes with the commutant of the family keeps the closed subspaces that the family keeps.** -/
theorem mem_closure_amp (h1 : ∃ j, a j = 1) (hmul : ∀ i j, ∃ k, a i * a j = a k) (hadj : ∀ j y z, ⟪y, a j z⟫_ℂ = ⟪b j y, z⟫_ℂ) (hb : ∀ j, ∃ k, b j = a k)
    {t : H →L[ℂ] H} (ht : ∀ S : H →L[ℂ] H, (∀ j x, S (a j x) = a j (S x)) → ∀ x, S (t x) = t (S x)) (x : PiLp 2 (fun _ : ι => H)) :
    amp t x ∈ (Submodule.span ℂ (range fun j => amp (a j) x)).topologicalClosure := by
  classical
  set D := (Submodule.span ℂ (range fun j => amp (a j) x)).topologicalClosure with hD
  have : CompleteSpace D := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- the family keeps `D`
  have k1 : ∀ i, ∀ d ∈ D, amp (a i) d ∈ D := fun i => by
    have h2 : Submodule.span ℂ (range fun j => amp (a j) x) ≤ D.comap (amp (a i)).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hmul i j
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, ?_⟩)
      show amp (a k) x = amp (a i) (amp (a j) x)
      ext l
      rw [amp_apply, amp_apply, amp_apply, ← hk]
      rfl
    exact fun d hd => Submodule.topologicalClosure_minimal _ h2 ((Submodule.isClosed_topologicalClosure _).preimage (amp (a i)).continuous) hd
  -- so its projection commutes with the family
  have k2 : ∀ i z, D.starProjection (amp (a i) z) = amp (a i) (D.starProjection z) := fun i z => by
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (k1 i _ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_)
    obtain ⟨k, hk⟩ := hb i
    have e : ⟪amp (a i) z - amp (a i) (D.starProjection z), w⟫_ℂ = ⟪z - D.starProjection z, amp (a k) w⟫_ℂ := by
      rw [← map_sub, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [amp_apply, amp_apply, ← hk, ← inner_conj_symm, hadj, inner_conj_symm]
    rw [e]
    exact Submodule.starProjection_inner_eq_zero _ _ (k1 k w hw)
  -- the entries of the projection commute with the family, so with `t`
  have k3 : ∀ z, D.starProjection (amp t z) = amp t (D.starProjection z) := fun z => by
    have split : ∀ (y : PiLp 2 (fun _ : ι => H)) (i : ι), D.starProjection y i = ∑ j, (coordOut i ∘L D.starProjection ∘L coordIn j) (y j) := fun y i => by
      conv_lhs => rw [← sum_coordIn y, map_sum]
      rw [← coordOut_apply, map_sum]
      rfl
    have amp_in : ∀ (s : H →L[ℂ] H) (j : ι) (y : H), amp s (coordIn j y) = coordIn j (s y) := fun s j y => by
      ext i
      rw [amp_apply, coordIn_apply, coordIn_apply]
      split_ifs
      · rfl
      · exact map_zero s
    ext i
    rw [amp_apply, split, split, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine ht (coordOut i ∘L D.starProjection ∘L coordIn j) (fun l y => ?_) (z j)
    show D.starProjection (coordIn j (a l y)) i = a l (D.starProjection (coordIn j y) i)
    rw [← amp_in, k2]
    rfl
  obtain ⟨j, hj⟩ := h1
  have k4 : x ∈ D := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, by
    show amp (a j) x = x
    rw [hj]; rfl⟩)
  rw [← Submodule.starProjection_eq_self_iff.2 k4, ← k3]
  exact Submodule.starProjection_apply_mem _ _

end amp

/-- A set closed under sums and real multiples comes close to every vector that is orthogonal, for the real inner product, to whatever is orthogonal to it. -/
theorem real_approx {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (K : Submodule ℝ F) (t : F)
    (h : ∀ z, (∀ x ∈ K, ⟪z, x⟫_ℝ = 0) → ⟪z, t⟫_ℝ = 0) {η : ℝ} (hη : 0 < η) : ∃ x ∈ K, ‖x - t‖ < η := by
  have h1 : t ∈ K.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    exact fun z hz => h z ((Submodule.mem_orthogonal' _ _).1 hz)
  obtain ⟨x, hx, h2⟩ := Metric.mem_closure_iff.1 h1 η hη
  exact ⟨x, hx, by rw [← dist_eq_norm, dist_comm]; exact h2⟩

/-- Approximation by combinations `∑ (c_j f_j + conj c_j g_j)` in a Hilbert space. -/
theorem approx_conj {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (f g : J → E) (t : E)
    (h : ∀ z, (∀ j, ⟪z, f j⟫_ℂ + conj ⟪z, g j⟫_ℂ = 0) → (⟪z, t⟫_ℂ).re = 0) {η : ℝ} (hη : 0 < η) :
    ∃ P : J →₀ ℂ, ‖(P.sum fun j c => c • f j + conj c • g j) - t‖ < η := by
  let Φ : (J →₀ ℂ) → E := fun P => P.sum fun j c => c • f j + conj c • g j
  have p1 : ∀ P Q, Φ (P + Q) = Φ P + Φ Q := fun P Q =>
    Finsupp.sum_add_index' (fun j => by simp) fun j c d => by rw [map_add, add_smul, add_smul]; abel
  have p2 : ∀ (r : ℝ) P, Φ ((r : ℂ) • P) = (r : ℂ) • Φ P := fun r P => by
    show ((r : ℂ) • P).sum _ = (r : ℂ) • P.sum _
    rw [Finsupp.sum_smul_index' fun j => by simp, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [smul_eq_mul, map_mul, Complex.conj_ofReal, smul_add, mul_smul, mul_smul]
  have e : ∀ j c, Φ (Finsupp.single j c) = c • f j + conj c • g j := fun j c => Finsupp.sum_single_index (by simp)
  let I : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let K : @Submodule ℝ E _ _ I.toNormedSpace.toModule :=
    { carrier := range Φ
      zero_mem' := ⟨0, Finsupp.sum_zero_index⟩
      add_mem' := by rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩; exact ⟨P + Q, p1 P Q⟩
      smul_mem' := by rintro r _ ⟨P, rfl⟩; exact ⟨(r : ℂ) • P, p2 r P⟩ }
  obtain ⟨_, ⟨P, rfl⟩, h2⟩ := @real_approx E _ I _ K t (fun z hz => h z fun j => by
    have a1 : (⟪z, Φ (Finsupp.single j 1)⟫_ℂ).re = 0 := hz _ ⟨_, rfl⟩
    have a2 : (⟪z, Φ (Finsupp.single j Complex.I)⟫_ℂ).re = 0 := hz _ ⟨_, rfl⟩
    rw [e, inner_add_right, inner_smul_right, inner_smul_right] at a1 a2
    generalize ⟪z, f j⟫_ℂ = p at a1 a2 ⊢
    generalize ⟪z, g j⟫_ℂ = q at a1 a2 ⊢
    refine Complex.ext ?_ ?_
    · simpa using a1
    · simp at a2 ⊢
      linarith) η hη
  exact ⟨P, h2⟩

section both

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {J : Type*} {a b : J → H →L[ℂ] H}

/-- **One combination approximates the operator on `x` and its adjoint on `y`.** -/
theorem approx_with_adjoint (h1 : ∃ j, a j = 1) (hmul : ∀ i j, ∃ k, a i * a j = a k) (hadj : ∀ j y z, ⟪y, a j z⟫_ℂ = ⟪b j y, z⟫_ℂ)
    (hb : ∀ j, ∃ k, b j = a k) {t t' : H →L[ℂ] H} (ht' : ∀ y z, ⟪y, t z⟫_ℂ = ⟪t' y, z⟫_ℂ)
    (ht : ∀ S : H →L[ℂ] H, (∀ j x, S (a j x) = a j (S x)) → ∀ x, S (t x) = t (S x)) (x y : H) {η : ℝ} (hη : 0 < η) :
    ∃ P : J →₀ ℂ, ‖(P.sum fun j c => c • a j x) - t x‖ < η ∧ ‖(P.sum fun j c => conj c • b j y) - t' y‖ < η := by
  let u : H → H → PiLp 2 (fun _ : Fin 2 => H) := fun p q => WithLp.toLp 2 ![p, q]
  have iu : ∀ (z : PiLp 2 (fun _ : Fin 2 => H)) p q, ⟪z, u p q⟫_ℂ = ⟪z 0, p⟫_ℂ + ⟪z 1, q⟫_ℂ := fun z p q => by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; rfl
  obtain ⟨P, hP⟩ := approx_conj (fun j => u (a j x) 0) (fun j => u 0 (b j y)) (u (t x) (t' y)) (fun z hz => by
    -- the condition on `z` is linear in the operator
    have k1 : ∀ s s' : H →L[ℂ] H, (∀ y z, ⟪y, s z⟫_ℂ = ⟪s' y, z⟫_ℂ) →
        ⟪z 0, s x⟫_ℂ + conj ⟪z 1, s' y⟫_ℂ = ⟪u (z 0) y, amp s (u x (z 1))⟫_ℂ := fun s s' hs => by
      rw [PiLp.inner_apply, Fin.sum_univ_two, inner_conj_symm, ← hs]
      rfl
    have k2 : ⟪u (z 0) y, amp t (u x (z 1))⟫_ℂ = 0 := by
      have h2 := mem_closure_amp h1 hmul hadj hb ht (u x (z 1))
      have h3 : Submodule.span ℂ (range fun j => amp (a j) (u x (z 1))) ≤ LinearMap.ker (innerSL ℂ (u (z 0) y)).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have h4 := hz j
        rw [iu, iu, inner_zero_right, inner_zero_right, add_zero, zero_add, k1 _ _ (hadj j)] at h4
        exact h4
      exact Submodule.topologicalClosure_minimal _ h3 (innerSL ℂ (u (z 0) y)).isClosed_ker h2
    rw [← k1 t t' ht'] at k2
    have k3 := congrArg Complex.re k2
    rw [Complex.add_re, Complex.conj_re] at k3
    rw [iu, Complex.add_re]
    exact k3) hη
  have c0 : ((P.sum fun j c => c • u (a j x) 0 + conj c • u 0 (b j y)) - u (t x) (t' y)) 0 = (P.sum fun j c => c • a j x) - t x := by
    rw [← coordOut_apply, map_sub, Finsupp.sum, map_sum, Finsupp.sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul]
    show P j • a j x + conj (P j) • (0 : H) = _
    rw [smul_zero, add_zero]
  have c1 : ((P.sum fun j c => c • u (a j x) 0 + conj c • u 0 (b j y)) - u (t x) (t' y)) 1 = (P.sum fun j c => conj c • b j y) - t' y := by
    rw [← coordOut_apply, map_sub, Finsupp.sum, map_sum, Finsupp.sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul]
    show P j • (0 : H) + conj (P j) • b j y = _
    rw [smul_zero, zero_add]
  refine ⟨P, ?_, ?_⟩
  · rw [← c0]; exact (PiLp.norm_apply_le _ _).trans_lt hP
  · rw [← c1]; exact (PiLp.norm_apply_le _ _).trans_lt hP

end both

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.mem_closure_amp
#print axioms RH.GravityLaw.RootIILimit.approx_with_adjoint
