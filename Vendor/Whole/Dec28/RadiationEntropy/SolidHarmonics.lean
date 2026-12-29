import Vendor.Whole.Dec28.RadiationEntropy.SphereModes

/-!
# Harmonic polynomials in four variables

Tom, 2026-12-28: "Prove the mode counts for light and fermions".

Small lemmas on the harmonic homogeneous polynomials of `SphereModes.lean`, used by `LightModes.lean` and `WeylModes.lean`, and one statement:

* **`har_dense`**: on the unit sphere every polynomial is a sum of harmonic homogeneous ones. (The tree's `RH.RotorLeeYang.spectral` says this in a chart with one more variable.) Its step is the tree's
  Fischer inner product: `q ↦ Δ(|x|² q)` is one to one, so a polynomial minus a multiple of `|x|²` is harmonic.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open MvPolynomial SpherePacking

/-- Real polynomials on four-space. -/
abbrev Poly := MvPolynomial (Fin 4) ℝ

/-- The harmonics of degree `l`. -/
abbrev Har (l : ℕ) : Submodule ℝ Poly := harmonicHomogeneousSubmodule 4 l

/-- The square of the distance to the centre. -/
abbrev rsq : Poly := radialPolynomial 4

theorem mem_har {l : ℕ} {p : Poly} : p ∈ Har l ↔ p.IsHomogeneous l ∧ polynomialLaplacian 4 p = 0 := by
  rw [mem_harmonicHomogeneousSubmodule, polynomialLaplacian_apply]

theorem euler4 {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l) : ∑ i, X i * pderiv i p = C (l : ℝ) * p := by
  simpa [nsmul_eq_mul] using hp.sum_X_mul_pderiv

theorem pd_X (i j : Fin 4) : pderiv i (X j : Poly) = if i = j then 1 else 0 := by
  classical
  rw [pderiv_X, Pi.single_apply]
  simp [eq_comm]

theorem pd_const {p : Poly} (hp : p.IsHomogeneous 0) (i : Fin 4) : pderiv i p = 0 := by
  have h := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous (Fin 4)).2 hp)
  rw [h, pderiv_C]

theorem lap_pderiv (p : Poly) (i : Fin 4) : polynomialLaplacian 4 (pderiv i p) = pderiv i (polynomialLaplacian 4 p) := by
  simp only [polynomialLaplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mvPolynomial_pderiv_commute j i p, mvPolynomial_pderiv_commute j i]

theorem lap_X_mul (p : Poly) (i : Fin 4) : polynomialLaplacian 4 (X i * p) = 2 * pderiv i p + X i * polynomialLaplacian 4 p := by
  rw [polynomialLaplacian_mul]
  have h1 : polynomialLaplacian 4 (X i : Poly) = 0 := by
    rw [polynomialLaplacian_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pd_X]; split <;> simp
  have h2 : ∑ j, pderiv j (X i : Poly) * pderiv j p = pderiv i p := by
    simp only [pd_X, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h1, h2, zero_mul, zero_add]

theorem har_pderiv {l : ℕ} {p : Poly} (hp : p ∈ Har (l + 1)) (i : Fin 4) : pderiv i p ∈ Har l := by
  obtain ⟨h1, h2⟩ := mem_har.1 hp
  exact mem_har.2 ⟨by simpa using h1.pderiv (i := i), by rw [lap_pderiv, h2, map_zero]⟩

theorem har_const {p : Poly} (hp : p.IsHomogeneous 0) : p ∈ Har 0 :=
  mem_har.2 ⟨hp, polynomialLaplacian_eq_zero_of_isHomogeneous_le_one p hp (by norm_num)⟩

/-- `q ↦ Δ(|x|² q)` is onto the homogeneous polynomials of a degree. -/
theorem lap_rsq_surj (m : ℕ) : Function.Surjective ((homogeneousLaplacian 4 m).comp (homogeneousRadialMultiplication 4 m)) := by
  refine LinearMap.injective_iff_surjective.1 ?_
  rw [injective_iff_map_eq_zero]
  intro q hq
  have h := fischer_homogeneousInner_radial_laplacian 4 m q (homogeneousRadialMultiplication 4 m q)
  have h0 : homogeneousLaplacian 4 m (homogeneousRadialMultiplication 4 m q) = 0 := hq
  rw [h0, Fischer.homogeneousInner_eq_polynomialInner, Fischer.homogeneousInner_eq_polynomialInner] at h
  have z : Fischer.polynomialInner 4 (q : Poly) ((0 : MvPolynomial.homogeneousSubmodule (Fin 4) ℝ m) : Poly) = 0 := by
    have := Fischer.polynomialInner_smul_right 4 (0 : ℝ) (q : Poly) 0
    simpa using this
  rw [z] at h
  have h1 : homogeneousRadialMultiplication 4 m q = 0 := Subtype.ext ((Fischer.polynomialInner_self_eq_zero 4 _).1 h)
  exact homogeneousRadialMultiplication_injective (by norm_num) m (by rw [h1, map_zero])

theorem eval_rsq {x : Fin 4 → ℝ} (hx : ∑ i, x i ^ 2 = 1) : eval x rsq = 1 := by simpa [radialPolynomial] using hx

theorem har_dense_hom : ∀ (k : ℕ) (p : Poly), p.IsHomogeneous k → ∃ q ∈ ⨆ l, Har l, ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 → eval x p = eval x q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp
    rcases lt_or_ge k 2 with hk | hk
    · exact ⟨p, Submodule.mem_iSup_of_mem k (mem_har.2 ⟨hp, polynomialLaplacian_eq_zero_of_isHomogeneous_le_one p hp (by omega)⟩), fun _ _ => rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      obtain ⟨q, hq⟩ := lap_rsq_surj m (homogeneousLaplacian 4 m ⟨p, hp⟩)
      have hq1 : polynomialLaplacian 4 (rsq * (q : Poly)) = polynomialLaplacian 4 p := congrArg Subtype.val hq
      obtain ⟨s, hs, hs2⟩ := ih m (by omega) q q.2
      refine ⟨(p - rsq * q) + s, Submodule.add_mem _ (Submodule.mem_iSup_of_mem (m + 2) (mem_har.2 ⟨?_, ?_⟩)) hs, fun x hx => ?_⟩
      · exact hp.sub (by simpa [Nat.add_comm] using (radialPolynomial_isHomogeneous 4).mul q.2)
      · rw [map_sub, hq1, sub_self]
      · rw [map_add, map_sub, map_mul, eval_rsq hx, one_mul, ← hs2 x hx]; ring

/-- **On the sphere every polynomial is a sum of harmonics.** -/
theorem har_dense (p : Poly) : ∃ q ∈ ⨆ l, Har l, ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 → eval x p = eval x q := by
  rw [← sum_homogeneousComponent p]
  generalize Finset.range (p.totalDegree + 1) = s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, fun _ _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨q, hq, h1⟩ := ih
    obtain ⟨r, hr, h2⟩ := har_dense_hom a _ (homogeneousComponent_isHomogeneous a p)
    exact ⟨r + q, add_mem hr hq, fun x hx => by rw [Finset.sum_insert ha, map_add, map_add, h1 x hx, h2 x hx]⟩

end RH.RadiationEntropy
