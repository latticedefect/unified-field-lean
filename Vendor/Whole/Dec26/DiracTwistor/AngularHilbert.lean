import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# How far a disturbed value can move

`near_values`: if a symmetric map has all its values on a dense union of finite-dimensional pieces, and `S ≠ 0` satisfies `T S = ℓ S + R` weakly with `‖R‖ ≤ b ‖S‖`, then `ℓ` is within `b` of the values of `T`.
The space need not be complete and `S` need not be in the domain of `T`. Nothing here is about the hole.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open scoped InnerProductSpace

/-- A symmetric map whose values all lie at least `δ` from `l` moves every vector by at least `δ` times its length, once `l` is taken off. -/
theorem symm_lower {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) {l δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ ν : ℝ, (∃ v ≠ 0, A v = (ν : ℂ) • v) → δ ≤ |ν - l|) (x : V) : δ * ‖x‖ ≤ ‖A x - (l : ℂ) • x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  set b := hA.eigenvectorBasis rfl
  rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : ⟪b i, A x - (l : ℂ) • x⟫_ℂ = ((hA.eigenvalues rfl i - l : ℝ) : ℂ) * ⟪b i, x⟫_ℂ := by
    rw [inner_sub_right, ← hA (b i) x, show A (b i) = _ from hA.apply_eigenvectorBasis rfl i, inner_smul_left, inner_smul_right]
    simp; ring
  rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hδ (hA.eigenvalues rfl i) ⟨b i, b.orthonormal.ne_zero i, hA.apply_eigenvectorBasis rfl i⟩
  gcongr

/-- **How far a disturbed value can move.** `T` is symmetric on a dense space that is a union of finite-dimensional pieces it keeps, and `S` satisfies `T S = ℓ S + R` in the weak sense,
with `‖R‖ ≤ b ‖S‖`. Then `ℓ` is no further than `b` from the values of `T`. -/
theorem near_values {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : Type*} [AddCommGroup E] [Module ℂ E] (ι : E →ₗ[ℂ] H) (hι : Function.Injective ι)
    (T : E →ₗ[ℂ] E) (F : ℕ → Submodule ℂ E) (hfin : ∀ n, FiniteDimensional ℂ (F n)) (hF : ∀ n, ∀ x ∈ F n, T x ∈ F n) (hcov : ∀ x, ∃ n, x ∈ F n)
    (hsym : ∀ x y, ⟪ι (T x), ι y⟫_ℂ = ⟪ι x, ι (T y)⟫_ℂ) (hdense : Dense (Set.range ι)) {S R : H} {l b δ : ℝ} (hb : 0 ≤ b) (hS : S ≠ 0) (hR : ‖R‖ ≤ b * ‖S‖)
    (heq : ∀ x, ⟪ι (T x), S⟫_ℂ = ⟪ι x, (l : ℂ) • S + R⟫_ℂ) (hδ : ∀ ν : ℝ, (∃ v ≠ 0, T v = (ν : ℂ) • v) → δ ≤ |ν - l|) : δ ≤ b := by
  by_contra hlt
  push Not at hlt
  have hδ0 : 0 < δ := hb.trans_lt hlt
  -- on each finite piece, `T - l` is bounded below, hence onto
  have low : ∀ x : E, δ * ‖ι x‖ ≤ ‖ι (T x - (l : ℂ) • x)‖ := fun x => by
    obtain ⟨n, hn⟩ := hcov x
    have := hfin n
    let j : F n →ₗ[ℂ] H := ι ∘ₗ (F n).subtype
    have hj : Function.Injective j := hι.comp (F n).injective_subtype
    let e : F n ≃ₗ[ℂ] LinearMap.range j := LinearEquiv.ofInjective j hj
    let T' : F n →ₗ[ℂ] F n := T.restrict (hF n)
    let A : LinearMap.range j →ₗ[ℂ] LinearMap.range j := e.toLinearMap ∘ₗ T' ∘ₗ e.symm.toLinearMap
    have he : ∀ y : F n, ((e y : LinearMap.range j) : H) = ι (y : E) := fun y => rfl
    have hAe : ∀ y : F n, A (e y) = e (T' y) := fun y => by simp [A]
    have hA : A.IsSymmetric := fun u v => by
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨v, rfl⟩ := e.surjective v
      rw [hAe, hAe, Submodule.coe_inner, Submodule.coe_inner, he, he, he, he]
      exact hsym _ _
    have hv : ∀ ν : ℝ, (∃ v ≠ 0, A v = (ν : ℂ) • v) → δ ≤ |ν - l| := fun ν ⟨v, h0, h1⟩ => by
      obtain ⟨v, rfl⟩ := e.surjective v
      rw [hAe, ← map_smul] at h1
      refine hδ ν ⟨(v : E), fun h => h0 ?_, congrArg Subtype.val (e.injective h1)⟩
      rw [show v = 0 from Subtype.ext h, map_zero]
    have := symm_lower hA hδ0.le hv (e ⟨x, hn⟩)
    rw [hAe, ← map_smul, ← map_sub, Submodule.coe_norm, Submodule.coe_norm, he, he] at this
    exact this
  have onto : ∀ y : E, ∃ x, T x - (l : ℂ) • x = y := fun y => by
    obtain ⟨n, hn⟩ := hcov y
    have := hfin n
    let T' : F n →ₗ[ℂ] F n := T.restrict (hF n) - (l : ℂ) • LinearMap.id
    have hT' : ∀ x : F n, ((T' x : F n) : E) = T x - (l : ℂ) • (x : E) := fun x => rfl
    have inj : Function.Injective T' := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 := low x
      rw [← hT', hx, ZeroMemClass.coe_zero, map_zero, norm_zero] at h1
      have h2 : ι (x : E) = 0 := norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (ι (x : E))]) (norm_nonneg _))
      exact Subtype.ext (hι (by rw [h2, ZeroMemClass.coe_zero, map_zero]))
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 inj ⟨y, hn⟩
    exact ⟨x, by rw [← hT', hx]⟩
  -- so `S` pairs weakly with every vector of the dense space
  have weak : ∀ z : H, δ * ‖⟪z, S⟫_ℂ‖ ≤ b * ‖z‖ * ‖S‖ := by
    refine fun z => isClosed_property hdense (p := fun z => δ * ‖⟪z, S⟫_ℂ‖ ≤ b * ‖z‖ * ‖S‖) (isClosed_le (by fun_prop) (by fun_prop)) (fun y => ?_) z
    obtain ⟨x, rfl⟩ := onto y
    have e1 : ⟪ι (T x - (l : ℂ) • x), S⟫_ℂ = ⟪ι x, R⟫_ℂ := by
      rw [map_sub, map_smul, inner_sub_left, heq, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      ring
    rw [e1]
    calc δ * ‖⟪ι x, R⟫_ℂ‖ ≤ δ * (‖ι x‖ * (b * ‖S‖)) := mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))) hδ0.le
      _ = b * (δ * ‖ι x‖) * ‖S‖ := by ring
      _ ≤ b * ‖ι (T x - (l : ℂ) • x)‖ * ‖S‖ := by gcongr; exact low x
  have h1 := weak S
  have h2 : 0 < ‖S‖ := norm_pos_iff.2 hS
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h1
  simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm] at h1
  nlinarith [mul_pos h2 h2]

end RH.DiracTwistor
