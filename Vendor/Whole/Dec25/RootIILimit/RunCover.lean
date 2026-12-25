import Vendor.Whole.Dec24.GravityLaw.CoverPlanck
import Vendor.Whole.Dec25.RootIILimit.SeedRun
import Vendor.Whole.Dec25.RootIILimit.RunPhysical

/-!
# A renormalisation of `(ħ, n)` alone that is `1` in the classical limit and serves a cover is `1`

A cover of the symmetry torus multiplies `ħ` and the circle `L` by `e^c` and moves the time by `c` (`CoverPlanck.lean`). With a renormalisation `Z` the coupling of the cover is that of the
original, a time `c` later, exactly when `Z (e^c ħ) n = Z ħ n` (`eps_ren_iff`).

* **`covariant_iff_one`** (B1): if `Z > 0` and `Z ħ n → 1` as `ħ → 0` at each `n`, then the couplings of `Z` have that covariance for one `c ≠ 0` exactly when `Z = 1`.
* **`no_fields_covariant`**, `no_fields_covariant_normalised`, `no_core_covariant`, `no_core_covariant_normalised` (B2): so for such a `Z` the lattices do not have the limit fields, and `CoreInputs'`
  fails, at any `ħ > 0`, for insertions of bounded slope and for insertions in units of their own fluctuation: both force `Z ħ n → 0`.
* `family_covariant`: a renormalisation that may depend on the circle, `Z_L(ħ, n) = F(ħ/L, n)`, does have the covariance under `(L, ħ) ↦ (e^c L, e^c ħ)`, for coupling and rate, with any `F > 0`.

**This is a scaling argument**: `Z (e^c ħ) = Z ħ` iterated towards `ħ = 0`, and `ħ/L` unchanged by a cover. It is dimensional analysis, stated for the tree's couplings.

**What this excludes and what it does not.** Excluded is one `Z` of `(ħ, n)` alone that serves a cover **and tends to `1` as `ħ → 0` at each `n`** (the condition `Z_classical` of
`Renormalised'`). Without that limit nothing is excluded: `Z ħ n = 1/(n + 1)` serves every cover, is not `1`, and runs to `0`. `GowdyCore'` and `GowdyExistenceWith` choose `Z` after `L`, so
the families of `family_covariant` are **not** excluded; under `Renormalised'` they are allowed when `F x n → 1` as `x → 0`. With them the covers relate the theories of different circles. Nothing here is a statement against `RootIIRen` or
`RootIIWindow`; neither is known to be satisfiable, and no instance of `CoreInputs'` is known. These are necessary conditions.

Used by name: `eps_ren_iff`, `rate_ren_iff` (`CoverPlanck.lean`), `core_Z_zero` (`SeedRun.lean`), `Z_zero_bounded`, `Z_zero_normalised`, `Z_zero_normalised_core` (`RunPhysical.lean`), `HasFields`
(`RunGap.lean`). `ren_same_fails` (`CoverPlanck.lean`) is the failure for the one factor `1 + |ħ|`. New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

/-! ## 1. The covariance -/

/-- A factor that is unchanged when `ħ` is multiplied by `e^c`, `c ≠ 0`, and that tends to `1` as `ħ → 0`, is `1`. -/
theorem eq_one_of_scale_invariant {Z : ℝ → ℕ → ℝ} (h1 : ∀ n, Tendsto (fun ħ => Z ħ n) (𝓝[>] 0) (𝓝 1)) {c : ℝ} (hc : c ≠ 0)
    (H : ∀ ħ, 0 < ħ → ∀ n, Z (Real.exp c * ħ) n = Z ħ n) {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) : Z ħ n = 1 := by
  have H' : ∀ x, 0 < x → Z (Real.exp (-|c|) * x) n = Z x n := fun x hx => by
    rcases abs_choice c with h | h
    · have := H (Real.exp (-c) * x) (by positivity) n
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
      rw [h, this]
    · rw [h, neg_neg, H x hx n]
  have it : ∀ k : ℕ, Z (Real.exp (-|c|) ^ k * ħ) n = Z ħ n := fun k => by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ', mul_assoc, H' _ (by positivity), ih]
  have hlt : Real.exp (-|c|) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (abs_pos.2 hc))
  have h0 : Tendsto (fun k : ℕ => Real.exp (-|c|) ^ k * ħ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => mem_Ioi.2 (by positivity)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt).mul_const ħ
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (it k).symm) ((h1 n).comp h0)

/-- **B1. A renormalisation of `(ħ, n)` alone that tends to `1` as `ħ → 0` at each `n` serves a cover exactly when it is `1`.** The limit `h1` is needed: `1/(n + 1)` serves every cover. -/
theorem covariant_iff_one {Z : ℝ → ℕ → ℝ} (hZ : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) (h1 : ∀ n, Tendsto (fun ħ => Z ħ n) (𝓝[>] 0) (𝓝 1)) {c : ℝ} (hc : c ≠ 0) :
    (∀ ħ, 0 < ħ → ∀ n τ, eps (gRen Z (Real.exp c * ħ)) n τ = eps (gRen Z ħ) n (τ + c)) ↔ ∀ ħ, 0 < ħ → ∀ n, Z ħ n = 1 := by
  have hp : ∀ {ħ : ℝ}, 0 < ħ → 0 < Real.exp c * ħ := fun h => mul_pos (Real.exp_pos c) h
  constructor
  · intro H ħ hħ n
    exact eq_one_of_scale_invariant h1 hc (fun x hx m => (CoverPlanck.eps_ren_iff hx (hZ x hx m) (hZ _ (hp hx) m) 0).1 (H x hx m 0)) hħ n
  · intro H ħ hħ n τ
    exact (CoverPlanck.eps_ren_iff hħ (hZ ħ hħ n) (hZ _ (hp hħ) n) τ).2 ((H _ (hp hħ) n).trans (H ħ hħ n).symm)

/-- **A renormalisation that depends on the circle through `ħ/L` serves all the covers**: coupling and rate of `(e^c L, e^c ħ)` at the time `τ` are those of `(L, ħ)` at `τ + c`. So the
exclusions below do not reach `GowdyExistenceWith`, which chooses `Z` after `L`. -/
theorem family_covariant {F : ℝ → ℕ → ℝ} (hF : ∀ x, 0 < x → ∀ n, 0 < F x n) {ħ L : ℝ} (hħ : 0 < ħ) (hL : 0 < L) (c : ℝ) (n : ℕ) (τ : ℝ) :
    eps (gRen (fun k => F (k / (Real.exp c * L))) (Real.exp c * ħ)) n τ = eps (gRen (fun k => F (k / L)) ħ) n (τ + c) ∧
      rate (Real.exp c * L) (gRen (fun k => F (k / (Real.exp c * L))) (Real.exp c * ħ)) (cCl (Real.exp c * ħ)) n τ =
        rate L (gRen (fun k => F (k / L)) ħ) (cCl ħ) n (τ + c) := by
  have hc := Real.exp_pos c
  have e : F (Real.exp c * ħ / (Real.exp c * L)) n = F (ħ / L) n := by rw [mul_div_mul_left _ _ hc.ne']
  have a : 0 < F (ħ / L) n := hF _ (div_pos hħ hL) n
  have b : 0 < F (Real.exp c * ħ / (Real.exp c * L)) n := e ▸ a
  exact ⟨(CoverPlanck.eps_ren_iff (Z := fun k => F (k / L)) (Z' := fun k => F (k / (Real.exp c * L))) hħ a b τ).2 e,
    (CoverPlanck.rate_ren_iff (Z := fun k => F (k / L)) (Z' := fun k => F (k / (Real.exp c * L))) hħ hL a b τ _).2 e⟩

/-! ## 2. No limit for one renormalisation that serves the covers -/

section exclusion

variable {κ : Type*} {T : WaveSystem κ} {L : ℝ} {Z : ℝ → ℕ → ℝ} (hZ : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) (h1 : ∀ n, Tendsto (fun ħ => Z ħ n) (𝓝[>] 0) (𝓝 1)) {c : ℝ} (hc : c ≠ 0)
  (H : ∀ ħ, 0 < ħ → ∀ n τ, eps (gRen Z (Real.exp c * ħ)) n τ = eps (gRen Z ħ) n (τ + c)) {ħ : ℝ} (hħ : 0 < ħ)
include hZ h1 hc H hħ

/-- Such a factor does not run to `0`. -/
theorem covariant_not_zero : ¬ Tendsto (fun n => Z ħ n) atTop (𝓝 0) := fun h =>
  one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ((covariant_iff_one hZ h1 hc).1 H ħ hħ n).symm) h)

variable (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
include hL hV

/-- **B2. No limit fields with insertions of bounded slope.** -/
theorem no_fields_covariant (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) : ¬ HasFields T L (gRen Z ħ) (fun _ => A) V := fun I =>
  covariant_not_zero hZ h1 hc H hħ (Z_zero_bounded hħ (hZ ħ hħ) hL hV hA I)

/-- **B2. No limit fields with insertions in units of their own fluctuation.** -/
theorem no_fields_covariant_normalised (hA : ∀ v, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A n v)) : ¬ HasFields T L (gRen Z ħ) (fun _ => A) V := fun I =>
  covariant_not_zero hZ h1 hc H hħ (Z_zero_normalised hħ (hZ ħ hħ) hL hV hA I)

/-- **B2 for `CoreInputs'`**, insertions of bounded slope, through `core_Z_zero`. -/
theorem no_core_covariant (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) : ¬ CoreInputs' T L (gRen Z ħ) (fun _ => A) V ρ θ := fun I =>
  covariant_not_zero hZ h1 hc H hħ (core_Z_zero hħ (hZ ħ hħ) hL hV hA I)

/-- **B2 for `CoreInputs'`**, insertions in units of their own fluctuation. -/
theorem no_core_covariant_normalised (hA : ∀ v, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A n v)) (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) :
    ¬ CoreInputs' T L (gRen Z ħ) (fun _ => A) V ρ θ := fun I =>
  covariant_not_zero hZ h1 hc H hħ (Z_zero_normalised_core hħ (hZ ħ hħ) hL hV I hA)

end exclusion

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.eq_one_of_scale_invariant
#print axioms RH.GravityLaw.RootIILimit.covariant_iff_one
#print axioms RH.GravityLaw.RootIILimit.family_covariant
#print axioms RH.GravityLaw.RootIILimit.covariant_not_zero
#print axioms RH.GravityLaw.RootIILimit.no_fields_covariant
#print axioms RH.GravityLaw.RootIILimit.no_fields_covariant_normalised
#print axioms RH.GravityLaw.RootIILimit.no_core_covariant
#print axioms RH.GravityLaw.RootIILimit.no_core_covariant_normalised
