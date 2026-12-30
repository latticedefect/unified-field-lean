import Mathlib
import Definitions.Def_RH_Triangle_Scattering

/-!
# Wave system, Track B, module 2: the abstract Lax–Phillips eigenvalue theorem for exponential scattering data

Plan: `dag/plans/2026-12-30_wave_system.md`, layer L4.

## Hits used

* `Definitions/Def_RH_Triangle_Scattering.lean`: `RH.Paths.Scattering.LaxPhillips` (the structure built here, field by field),
  `LaxPhillips.K = (Dp ⊔ Dm)ᗮ`, `LaxPhillips.Z t x = K.starProjection (U t x)`, `LaxPhillips.IsEigen`.
* Mathlib: `Submodule.inf_orthogonal` (`K₁ᗮ ⊓ K₂ᗮ = (K₁ ⊔ K₂)ᗮ`), `Submodule.inner_starProjection_left_eq_right`,
  `Submodule.starProjection_eq_self_iff`, `LinearIsometryEquiv.inner_map_map`, `Complex.exp_eq_one_iff`.

## The theorem

An **exponential scattering system** (`ExpSystem`) on a Hilbert space `H` is a unitary group `U`, an incoming subspace `Dm`
(`U t Dm ⊆ Dm` for `t ≤ 0`), and vectors `e i ⊥ Dm` with rates `μ i` such that, for `t ≥ 0`,
`U(−t) e_i ≡ e^{conj(μ_i) t} e_i  (mod Dm)`. This is the shape of the translation representation: on `L²(ℝ)` with `U` the
translations and `Dm` the functions supported in `(−∞, 0]`, `e_i(x) = 1_{x ≥ 0} e^{conj(μ_i) x}` (module `HalfLine`).

From these data alone:
* `toLP`: with `Dp = Dmᗮ ⊓ ⋂ᵢ (ℂ e_i)ᗮ`, the system is a `LaxPhillips` structure (`outgoing` from the shift relation and the
  incoming property, by unitarity).
* `inner_e_Z`: **the key identity.** For `x ∈ K` and `t ≥ 0`, `⟪e_i, Z(t) x⟫ = e^{μ_i t} ⟪e_i, x⟫`: each `e_i` is an eigenvector
  of `Z(t)*` with eigenvalue `e^{conj(μ_i) t}`. Special case `inner_e_U_self`: `⟪e_i, U(t) e_i⟫ = e^{μ_i t} ‖e_i‖²`.
* `eq_zero_of_inner_e`: the `e_i` are complete in `K` (a vector of `K` orthogonal to every `e_i` lies in `Dp ∩ Dpᗮ`).
* **`isEigen_imp`**: every eigenvalue of the Lax–Phillips semigroup is one of the `μ_i`. No hypothesis.
* **`Z_eigen_of_minimal`, `isEigen_of_minimal`**: if `x ∈ K` meets `e_j` and is orthogonal to every other `e_i`, then
  `Z(t) x = e^{μ_j t} x` for `t ≥ 0`, so `μ_j` is an eigenvalue.
* **`isEigen_iff_of_orthogonal`**: if the `e_i` are nonzero and pairwise orthogonal, the eigenvalues are exactly the `μ_i`.
* `mem_K_iff_single`, `Z_single` (one vector `e`): `K = ℂ e` and `Z(t) e = e^{μ t} e`.

**What it teaches.** The scattering system's eigenvalues are forced by the one relation `U(−t) e ≡ e^{conj(μ) t} e` modulo the
incoming space: the exponential profiles that the left translation only rescales are the eigenvectors of `Z(t)*`, and
completeness of the profiles in `K` turns that into a statement about `Z(t)` itself. The only place the profiles' geometry
enters the converse is minimality (`e_j` not in the closed span of the others); for profiles in separate channels it is free.

## What is not here

The converse for a family on one line without minimality: it fails in general (a non-Blaschke family is complete in
`L²(0, ∞)` by Müntz–Szász, then `Dp = 0` and `Z(t)` is the isometric right shift, with no eigenvalues). Minimality for a
Blaschke family needs Hardy-space theory (module `HalfLine`, report).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackB

open RH.Paths.Scattering
open scoped InnerProductSpace ComplexConjugate

/-- `e^{a t} = e^{b t}` for every `t ≥ 0` forces `a = b`. -/
theorem eq_of_exp_mul_eq {a b : ℂ} (h : ∀ t : ℝ, 0 ≤ t → Complex.exp (a * t) = Complex.exp (b * t)) : a = b := by
  by_contra hne
  have hc : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hr : 0 < ‖a - b‖ := norm_pos_iff.mpr hc
  have ht := h (Real.pi / ‖a - b‖) (by positivity)
  have h1 : Complex.exp ((a - b) * ((Real.pi / ‖a - b‖ : ℝ) : ℂ)) = 1 := by
    rw [sub_mul, Complex.exp_sub, ht, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have hn' := congrArg norm hn
  have e1 : ‖(a - b) * ((Real.pi / ‖a - b‖ : ℝ) : ℂ)‖ = Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_div_cancel₀ _ hr.ne']
  have e2 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    simp [Complex.norm_intCast, abs_of_pos Real.pi_pos]
  rw [e1, e2] at hn'
  have h2 : (2 : ℝ) * |(n : ℝ)| = 1 := by
    have := Real.pi_pos
    nlinarith
  have h3 : (2 * |n| : ℤ) = 1 := by exact_mod_cast h2
  omega

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Exponential scattering data** on a Hilbert space: a unitary group, an incoming subspace, and profiles `e i ⊥ Dm` that
the backward evolution only rescales, modulo `Dm`: `U(−t) e_i − e^{conj(μ_i) t} e_i ∈ Dm` for `t ≥ 0`. -/
structure ExpSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ι : Type*) where
  U : ℝ → H ≃ₗᵢ[ℂ] H
  U_zero : ∀ x, U 0 x = x
  U_add : ∀ t s x, U (t + s) x = U t (U s x)
  Dm : Submodule ℂ H
  incoming : ∀ t, t ≤ 0 → ∀ x ∈ Dm, U t x ∈ Dm
  e : ι → H
  μ : ι → ℂ
  e_orth : ∀ i, e i ∈ Dmᗮ
  shift : ∀ i, ∀ t : ℝ, 0 ≤ t → U (-t) (e i) - Complex.exp (conj (μ i) * t) • e i ∈ Dm

namespace ExpSystem

variable {ι : Type*} (S : ExpSystem H ι)

theorem U_neg (t : ℝ) (x : H) : S.U t (S.U (-t) x) = x := by
  rw [← S.U_add, add_neg_cancel, S.U_zero]

/-- `U(t)* = U(−t)`. -/
theorem inner_U_right (t : ℝ) (x y : H) : ⟪x, S.U t y⟫_ℂ = ⟪S.U (-t) x, y⟫_ℂ := by
  conv_lhs => rw [← S.U_neg t x]
  exact LinearIsometryEquiv.inner_map_map _ _ _

/-- **The outgoing subspace**: orthogonal to `Dm` and to every profile. -/
def Dp : Submodule ℂ H := S.Dmᗮ ⊓ ⨅ i, (ℂ ∙ S.e i)ᗮ

theorem mem_Dp {x : H} : x ∈ S.Dp ↔ x ∈ S.Dmᗮ ∧ ∀ i, ⟪S.e i, x⟫_ℂ = 0 := by
  simp only [Dp, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem Dp_closed : IsClosed (S.Dp : Set H) := by
  rw [Dp, Submodule.coe_inf, Submodule.coe_iInf]
  exact (Submodule.isClosed_orthogonal _).inter (isClosed_iInter fun i => Submodule.isClosed_orthogonal _)

/-- `U(t)` keeps `Dmᗮ` for `t ≥ 0`. -/
theorem U_mem_Dm_orth {t : ℝ} (ht : 0 ≤ t) {x : H} (hx : x ∈ S.Dmᗮ) : S.U t x ∈ S.Dmᗮ := by
  rw [Submodule.mem_orthogonal]
  intro d hd
  rw [S.inner_U_right]
  exact Submodule.inner_right_of_mem_orthogonal (S.incoming (-t) (by linarith) d hd) hx

/-- **The adjoint relation**: for `x ⊥ Dm` and `t ≥ 0`, `⟪e_i, U(t) x⟫ = e^{μ_i t} ⟪e_i, x⟫`. -/
theorem inner_e_U {t : ℝ} (ht : 0 ≤ t) (i : ι) {x : H} (hx : x ∈ S.Dmᗮ) :
    ⟪S.e i, S.U t x⟫_ℂ = Complex.exp (S.μ i * t) * ⟪S.e i, x⟫_ℂ := by
  rw [S.inner_U_right]
  have hd := S.shift i t ht
  have h0 := Submodule.inner_right_of_mem_orthogonal hd hx
  rw [inner_sub_left, inner_smul_left, sub_eq_zero] at h0
  rw [h0, ← Complex.exp_conj, map_mul, Complex.conj_conj, Complex.conj_ofReal]

/-- **The key computation**: `⟪e_i, U(t) e_i⟫ = e^{μ_i t} ‖e_i‖²` for `t ≥ 0`. -/
theorem inner_e_U_self {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    ⟪S.e i, S.U t (S.e i)⟫_ℂ = Complex.exp (S.μ i * t) * ((‖S.e i‖ ^ 2 : ℝ) : ℂ) := by
  rw [S.inner_e_U ht i (S.e_orth i), inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem outgoing (t : ℝ) (ht : 0 ≤ t) (x : H) (hx : x ∈ S.Dp) : S.U t x ∈ S.Dp := by
  rw [S.mem_Dp] at hx ⊢
  refine ⟨S.U_mem_Dm_orth ht hx.1, fun i => ?_⟩
  rw [S.inner_e_U ht i hx.1, hx.2 i, mul_zero]

/-- **The Lax–Phillips system** of exponential scattering data. -/
def toLP : LaxPhillips H where
  U := S.U
  U_zero := S.U_zero
  U_add := S.U_add
  Dp := S.Dp
  Dm := S.Dm
  Dp_closed := S.Dp_closed
  outgoing := S.outgoing
  incoming := S.incoming
  orth := inf_le_left

theorem toLP_U : S.toLP.U = S.U := rfl

theorem toLP_Dp : S.toLP.Dp = S.Dp := rfl

theorem toLP_Dm : S.toLP.Dm = S.Dm := rfl

theorem mem_K {x : H} : x ∈ S.toLP.K ↔ x ∈ S.Dpᗮ ∧ x ∈ S.Dmᗮ := by
  show x ∈ (S.Dp ⊔ S.Dm)ᗮ ↔ _
  rw [← Submodule.inf_orthogonal, Submodule.mem_inf]

/-- Every profile lies in the interaction space `K`. -/
theorem e_mem_K (i : ι) : S.e i ∈ S.toLP.K := by
  rw [S.mem_K]
  refine ⟨?_, S.e_orth i⟩
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [inner_eq_zero_symm]
  exact (S.mem_Dp.1 hy).2 i

/-- **The profiles are complete in `K`.** -/
theorem eq_zero_of_inner_e {x : H} (hx : x ∈ S.toLP.K) (h : ∀ i, ⟪S.e i, x⟫_ℂ = 0) : x = 0 := by
  rw [S.mem_K] at hx
  have hp : x ∈ S.Dp := S.mem_Dp.2 ⟨hx.2, h⟩
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hp hx.1)

theorem Z_mem_K (t : ℝ) (x : H) : S.toLP.Z t x ∈ S.toLP.K :=
  Submodule.starProjection_apply_mem _ _

/-- **The key identity**: on `K`, `⟪e_i, Z(t) x⟫ = e^{μ_i t} ⟪e_i, x⟫` for `t ≥ 0`. -/
theorem inner_e_Z {t : ℝ} (ht : 0 ≤ t) (i : ι) {x : H} (hx : x ∈ S.toLP.K) :
    ⟪S.e i, S.toLP.Z t x⟫_ℂ = Complex.exp (S.μ i * t) * ⟪S.e i, x⟫_ℂ := by
  have hP : S.toLP.K.starProjection (S.e i) = S.e i :=
    (Submodule.starProjection_eq_self_iff).2 (S.e_mem_K i)
  show ⟪S.e i, S.toLP.K.starProjection (S.U t x)⟫_ℂ = _
  rw [← Submodule.inner_starProjection_left_eq_right, hP]
  exact S.inner_e_U ht i ((S.mem_K.1 hx).2)

/-- **Every eigenvalue is a rate**: `IsEigen ν → ∃ i, ν = μ i`. -/
theorem isEigen_imp {ν : ℂ} (h : S.toLP.IsEigen ν) : ∃ i, ν = S.μ i := by
  obtain ⟨x, hxK, hx0, hx⟩ := h
  by_contra hno
  push Not at hno
  apply hx0
  refine S.eq_zero_of_inner_e hxK fun i => ?_
  by_contra ha
  apply hno i
  refine eq_of_exp_mul_eq fun t ht => ?_
  have h1 := S.inner_e_Z ht i hxK
  rw [hx t ht, inner_smul_right] at h1
  exact mul_right_cancel₀ ha h1

/-- **A minimal profile gives an eigenvector**: if `x ∈ K` meets `e_j` and is orthogonal to every other profile, then
`Z(t) x = e^{μ_j t} x` for every `t ≥ 0`. -/
theorem Z_eigen_of_minimal {j : ι} {x : H} (hxK : x ∈ S.toLP.K) (hother : ∀ i, i ≠ j → ⟪S.e i, x⟫_ℂ = 0)
    {t : ℝ} (ht : 0 ≤ t) : S.toLP.Z t x = Complex.exp (S.μ j * t) • x := by
  rw [← sub_eq_zero]
  refine S.eq_zero_of_inner_e (Submodule.sub_mem _ (S.Z_mem_K t x) (Submodule.smul_mem _ _ hxK)) fun i => ?_
  rw [inner_sub_right, inner_smul_right, S.inner_e_Z ht i hxK]
  by_cases hij : i = j
  · subst hij; ring
  · rw [hother i hij]; ring

theorem isEigen_of_minimal {j : ι} {x : H} (hxK : x ∈ S.toLP.K) (hj : ⟪S.e j, x⟫_ℂ ≠ 0)
    (hother : ∀ i, i ≠ j → ⟪S.e i, x⟫_ℂ = 0) : S.toLP.IsEigen (S.μ j) := by
  refine ⟨x, hxK, ?_, fun t ht => S.Z_eigen_of_minimal hxK hother ht⟩
  rintro rfl
  exact hj (inner_zero_right _)

/-- **Separate channels**: for nonzero, pairwise orthogonal profiles, the eigenvalues are exactly the rates. -/
theorem isEigen_iff_of_orthogonal (h0 : ∀ i, S.e i ≠ 0) (horth : ∀ i j, i ≠ j → ⟪S.e i, S.e j⟫_ℂ = 0) (ν : ℂ) :
    S.toLP.IsEigen ν ↔ ∃ i, ν = S.μ i := by
  refine ⟨S.isEigen_imp, ?_⟩
  rintro ⟨j, rfl⟩
  exact S.isEigen_of_minimal (S.e_mem_K j) (fun h => h0 j (inner_self_eq_zero.mp h))
    fun i hij => horth i j hij

/-- Each profile of a family of separate channels is an eigenvector: `Z(t) e_j = e^{μ_j t} e_j`. -/
theorem Z_e_of_orthogonal (horth : ∀ i j, i ≠ j → ⟪S.e i, S.e j⟫_ℂ = 0) (j : ι) {t : ℝ} (ht : 0 ≤ t) :
    S.toLP.Z t (S.e j) = Complex.exp (S.μ j * t) • S.e j :=
  S.Z_eigen_of_minimal (S.e_mem_K j) (fun i hij => horth i j hij) ht

/-! ## One profile -/

/-- With one profile, `K = ℂ e`. -/
theorem mem_K_iff_single [Unique ι] {x : H} : x ∈ S.toLP.K ↔ x ∈ ℂ ∙ S.e default := by
  constructor
  · intro hx
    by_cases he : S.e default = 0
    · have : x = 0 := S.eq_zero_of_inner_e hx fun i => by rw [Unique.eq_default i, he, inner_zero_left]
      rw [this]; exact Submodule.zero_mem _
    · have hn : ⟪S.e default, S.e default⟫_ℂ ≠ 0 := fun h => he (inner_self_eq_zero.mp h)
      set c := ⟪S.e default, x⟫_ℂ / ⟪S.e default, S.e default⟫_ℂ
      have : x - c • S.e default = 0 := by
        refine S.eq_zero_of_inner_e (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (S.e_mem_K _))) fun i => ?_
        rw [Unique.eq_default i, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hn, sub_self]
      rw [sub_eq_zero.mp this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.smul_mem _ _ (S.e_mem_K _)

/-- With one profile, `Z(t) e = e^{μ t} e` for `t ≥ 0`. -/
theorem Z_single [Unique ι] {t : ℝ} (ht : 0 ≤ t) :
    S.toLP.Z t (S.e default) = Complex.exp (S.μ default * t) • S.e default :=
  S.Z_eigen_of_minimal (S.e_mem_K _) (fun i hi => absurd (Unique.eq_default i) hi) ht

/-- With one nonzero profile, the only eigenvalue is its rate. -/
theorem isEigen_iff_single [Unique ι] (he : S.e default ≠ 0) (ν : ℂ) : S.toLP.IsEigen ν ↔ ν = S.μ default := by
  rw [S.isEigen_iff_of_orthogonal (fun i => by rwa [Unique.eq_default i])
    (fun i j hij => absurd ((Unique.eq_default i).trans (Unique.eq_default j).symm) hij)]
  exact ⟨fun ⟨i, hi⟩ => by rwa [Unique.eq_default i] at hi, fun h => ⟨default, h⟩⟩

end ExpSystem

end RH.WaveSystem.TrackB
