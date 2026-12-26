import Vendor.Whole.Dec25.ColeyProblems.Gravity
import Vendor.Whole.Dec25.PenroseFocusing.Focusing
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Principal
import Vendor.Whole.Dec24.PenroseProcess.MyersPerryProcess
import Vendor.Whole.Dec24.GravityLaw.Gowdy

/-!
# Cosmic censorship and the Penrose inequality on the families of exact holes

Coley's P1 (weak cosmic censorship) and P3 (the Penrose inequality), on the families of solutions the tree has proved to be
vacuum: Kerr (`RH.GravityLaw.KerrVacuum.kerr_isVacuum`) and Myers–Perry with equal spins in every even dimension
(`RH.GravityLaw.MyersPerryVacuum.mpMetric_isVacuum`).

* **`kerr_censorship`, censorship on the Kerr family, in three parts.** (1) Light is trapped at some radius exactly when `a² < M²`
  (`RH.PenroseFocusing.exists_trapped_iff`), that is when `J = Ma < M²` for `0 ≤ a`, `0 < M`. (2) Past the bound, `M² < a²`, every
  principal null curve is a null geodesic of `kerrBL M a` on all of `ℝ`, running from `r = −∞` to `r = +∞` through `r = 0`
  (`RH.GravityLaw.KerrGeodesic.principal_complete`): no horizon hides the region near `r = 0` from infinity. (3) At the bound `a = M`
  a scattered scalar wave changes `M² − J` by a non-negative amount, so the extremal hole is not pushed past it (`no_overspin`).
  So on Kerr, censorship holds exactly where `J ≤ M²`, fails past it, and the bound is not crossed by a wave from the extremal
  side.
* **`mp_penrose`**: for every `k` (dimension `2k + 4`), the irreducible mass of the equal-spin Myers–Perry hole is at most its mass
  parameter, with equality exactly when the spin is zero (`RH.PenroseProcess.mpIrr_ratio`): the hole without spin of the same
  horizon area has the smaller mass, which is the Penrose inequality on this family. The area here is `mpAreaUnit`, the tree's
  definition of the area over the unit sphere's; that it is the integral of `mpMetric` over the horizon is not proved for `k ≥ 1`.

* **`bkl_locality_gowdy`, P14 on the T³ Gowdy class.** Coley: "Prove the BKL locality conjecture in the general inhomogeneous
  context." For every vacuum T³ Gowdy space-time (`P`, `Q` C³ and periodic, `λ` C²), toward the singularity each point of the circle
  decouples from its neighbours: along the cone `|θ − θ₀| ≤ e^(−τ)` of every `θ₀` the velocity tends to `(v(θ₀), 0)` and every term
  with a `θ`-derivative tends to `0`, so the point moves as a homogeneous (Kasner) solution would; `λ_τ → v²` and the energy tends to
  `½ ∫ v²` (`RH.GravityLaw.Gowdy.points_decouple`, Ringström's decoupling, 2009). What is not here: `|v| < 1` off a small set, the Kasner
  limit of the metric at each point, and the general inhomogeneous case.

Triviality check: (1) and (2) are the tree's theorems put side by side; what is new is the reading, that the three parts meet
exactly at `J = M²`. `mp_penrose` is the inequality `R ≤ √(R² + a²)` once `mpIrr_ratio` is known.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open Real RH.GravityLaw RH.GravityLaw.Horizon

/-- **Weak cosmic censorship on the Kerr family.** -/
theorem kerr_censorship (M a θ : ℝ) :
    ((∃ r : ℝ, r ≠ 0 ∧ Del M a r ≠ 0 ∧ RH.PenroseFocusing.Trapped M a r θ) ↔ a ^ 2 < M ^ 2) ∧
    (M ^ 2 < a ^ 2 → ∀ {ε θ₀ : ℝ}, ε ^ 2 = 1 → sin θ₀ ≠ 0 → cos θ₀ ≠ 0 →
      ∃ γ : ℝ → Coord 4, IsGeodesic (kerrBL M a) γ ∧ ∀ s, γ s 1 = ε * s ∧ γ s 2 = θ₀ ∧
        RH.GravityLaw.KerrGeodesic.vel γ s = RH.GravityLaw.KerrGeodesic.principal M a (ε * s) ε ∧
        quad (kerrBL M a) (γ s) (RH.GravityLaw.KerrGeodesic.vel γ s) = 0) ∧
    (a = M → 0 < M → ∀ {om m lam : ℝ} {R T : ℂ} {u u' : ℝ → ℂ}, om ≠ 0 →
      RH.GravityLaw.Greybody.IsExtremalScattering M om m lam R T u u' →
      0 ≤ RH.GravityLaw.Greybody.gapMJ ((M, RH.FabricEntropy.angMom M M) + RH.GravityLaw.Greybody.absorbed om m R)) :=
  ⟨RH.PenroseFocusing.exists_trapped_iff M a θ,
    fun h _ _ hε hs hc => RH.GravityLaw.KerrGeodesic.principal_complete h hε hs hc,
    fun _ hM _ _ _ _ _ _ _ hom hs => (no_overspin hM hom hs).2⟩

/-- On the Kerr family with `0 ≤ a` and `M > 0`, a trapped region exists exactly when `J < M²`. -/
theorem kerr_trapped_iff_J {M a θ : ℝ} (ha : 0 ≤ a) (hM : 0 < M) :
    (∃ r : ℝ, r ≠ 0 ∧ Del M a r ≠ 0 ∧ RH.PenroseFocusing.Trapped M a r θ) ↔ RH.FabricEntropy.angMom M a < M ^ 2 := by
  rw [RH.PenroseFocusing.exists_trapped_iff, RH.FabricEntropy.angMom]
  constructor
  · intro h
    have : a < M := by nlinarith
    nlinarith
  · intro h
    have : a < M := by nlinarith
    nlinarith

/-- **The Penrose inequality on the equal-spin Myers–Perry family, every even dimension**: the irreducible mass is at most the mass
parameter, with equality exactly at zero spin. -/
theorem mp_penrose (k : ℕ) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    RH.PenroseProcess.mpIrr k R a ≤ RH.QueensKerr.mpMass k R a ∧
      (RH.PenroseProcess.mpIrr k R a = RH.QueensKerr.mpMass k R a ↔ a = 0) := by
  have hm := RH.QueensKerr.mpMass_pos k hR a
  have hr := RH.PenroseProcess.mpIrr_ratio k hR a
  have hS : 0 < R ^ 2 + a ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hS
  have hle : R ≤ √(R ^ 2 + a ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
  have e : RH.PenroseProcess.mpIrr k R a = RH.QueensKerr.mpMass k R a * (R / √(R ^ 2 + a ^ 2)) := by
    rw [← hr]; field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    have : R / √(R ^ 2 + a ^ 2) ≤ 1 := (div_le_one hs).2 hle
    nlinarith
  · rw [e]
    constructor
    · intro h
      have h1 : R / √(R ^ 2 + a ^ 2) = 1 := by
        have := mul_left_cancel₀ hm.ne' (h.trans (mul_one _).symm)
        exact this
      have h2 : R = √(R ^ 2 + a ^ 2) := by
        field_simp at h1; linarith
      have h3 : R ^ 2 = R ^ 2 + a ^ 2 := by
        have := Real.sq_sqrt hS.le
        rw [← h2] at this
        exact this
      nlinarith
    · rintro rfl
      simp [Real.sqrt_sq hR.le, div_self hR.ne']

/-- **BKL locality on the T³ Gowdy class** (Coley's P14 for vacuum Gowdy space-times): every point of the circle decouples from its
neighbours toward the singularity. -/
theorem bkl_locality_gowdy {P Q lam : Coord 2 → ℝ} {T0 ℓ : ℝ} (hℓ : 0 < ℓ)
    (smP : ∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 3 P r) (smQ : ∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 3 Q r)
    (smL : ∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 2 lam r)
    (perP : ∀ t x, T0 < t → P (Gowdy.pt t (x + ℓ)) = P (Gowdy.pt t x))
    (perQ : ∀ t x, T0 < t → Q (Gowdy.pt t (x + ℓ)) = Q (Gowdy.pt t x))
    (hvac : IsVacuum (Gowdy.gowdy P Q lam) (Gowdy.base ⁻¹' Gowdy.late T0)) :
    ∃ v : ℝ → ℝ, (∀ θ, Gowdy.FreeLimit P Q (v θ) (Gowdy.coneF θ)) ∧
      (∀ θ, Filter.Tendsto (coordPartial 0 lam) (Gowdy.coneF θ) (nhds (v θ ^ 2))) ∧
      Filter.Tendsto (Gowdy.energy P Q ℓ) Filter.atTop (nhds (1 / 2 * ∫ x in (0 : ℝ)..ℓ, v x ^ 2)) :=
  (Gowdy.points_decouple hℓ smP smQ smL perP perQ hvac).2.2

end RH.ColeyProblems
