import Vendor.Whole.Jan01.OneThread.Thread
import Vendor.Whole.Dec30.EinsteinLimit.Vacuum
import Vendor.Whole.Dec24.GravityLaw.GowdyArea

/-!
# The quantum lattice follows the law of gravity, when its number is zero

**In plain words.** `Thread.lean` follows the number `Λ` of one law of gravity. If that number is zero, its empty space has no heat and carries waves. The quantum lattice of tables, with Planck's constant `ħ`, follows those waves as `ħ → 0`: every one of them in the table, and nothing that the law does not allow. The law is not put in as Einstein's equation; it is any law that is a form, turns with the frame and reads the curvature.

* `LawPair`: with some periodic `λ` the metric obeys the law with no source.
* **`quantum_follows_law`**: `rootIIVacuum` for the law itself.

**What it is not.** The metrics are Gowdy's, with two symmetries; the points grow as `ħ → 0`. For a number that is not zero no such theorem is here.

Used by name: `rootIIVacuum` (`EinsteinLimit`), `gowdy_isMetricOn`, `isLorentzianAt_gowdy`, `einstein_iff_ricci`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneThread

open Set Filter RH.CascadeBoxes RH.GravityLaw RH.GravityLaw.Covariance RH.FromSymmetry RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit

open scoped Topology
attribute [-instance] Classical.decEq Classical.propDecidable

variable {i₀ : Fin 4} {Φ : Flux} {N : ℝ}

/-- **A law with the number zero, and no source, is the vacuum equation.** -/
theorem Number.vacuum_iff (h : Number i₀ Φ N 0) {g : MetricField 4} {V : Set (Coord 4)} (hV : IsOpen V) (hg : IsMetricOn g V) (hL : ∀ p ∈ V, IsLorentzianAt g p) : Obeys i₀ Φ N g 0 V ↔ IsVacuum g V := by
  have h1 := h.reads g 0 V 1 hV hg hL
  rw [mul_one] at h1
  rw [h1]
  refine forall₂_congr fun p hp => ?_
  have z := zero_iff (α := 1) (β := -(1 / 2)) hg hp one_ne_zero (by norm_num) 0
  have m : (∀ k j, einsteinTensor g k j p + 0 * g p k j = 1 * (0 : MetricField 4) p k j) ↔ (1 : ℝ) • ricM g p + (-(1 / 2) * scalarCurvature g p + 0) • g p = 0 := by
    rw [← Matrix.ext_iff]
    refine forall₂_congr fun k j => ?_
    show ricci g k j p - 1 / 2 * scalarCurvature g p * g p k j + 0 * g p k j = 1 * 0 ↔ 1 * ricci g k j p + (-(1 / 2) * scalarCurvature g p + 0) * g p k j = 0
    constructor <;> intro e <;> linarith
  rw [m, z]
  simp

/-- Gowdy's metric obeys the law of number zero exactly if it is a vacuum. -/
theorem Number.gowdy_iff (h : Number i₀ Φ N 0) {P P' lam : Coord 2 → ℝ} {S : Set (Coord 2)} (hS : IsOpen S) (hP : ∀ r ∈ S, ContDiffAt ℝ 2 P r) (hP' : ∀ r ∈ S, ContDiffAt ℝ 2 P' r) (hl : ∀ r ∈ S, ContDiffAt ℝ 2 lam r) :
    Obeys i₀ Φ N (Gowdy.gowdy P P' lam) 0 (Gowdy.base ⁻¹' S) ↔ IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' S) :=
  h.vacuum_iff (hS.preimage (by unfold Gowdy.base; fun_prop)) (GowdyArea.gowdy_isMetricOn hP hP' hl) fun _ _ => Gowdy.isLorentzianAt_gowdy _ _ _ _

/-- **Some periodic `λ` makes `(P, P', λ)` obey the law, with no source.** -/
def LawPair (i₀ : Fin 4) (Φ : Flux) (N L : ℝ) (P P' : Coord 2 → ℝ) (S : Set (Coord 2)) : Prop :=
  ∃ lam : Coord 2 → ℝ, (∀ r ∈ S, ContDiffAt ℝ 2 lam r) ∧ (∀ t x, Gowdy.pt t x ∈ S → lam (Gowdy.pt t (x + L)) = lam (Gowdy.pt t x)) ∧ Obeys i₀ Φ N (Gowdy.gowdy P P' lam) 0 (Gowdy.base ⁻¹' S)

/-- **The quantum lattice follows the law of gravity.** Let the law have the number zero. For every wave system and every length of the circle the lattices of tables, on a number of points that grows as `ħ → 0`, follow every Gowdy metric in the table that obeys the law, by unit states of bounded energy without ripples and with total momentum zero; and every metric that such states follow obeys the law. -/
theorem quantum_follows_law (h : Number i₀ Φ N 0) (T : WaveSystem ℕ) (L : ℝ) (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (M : ℝ → ℕ),
    Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ M ħ) ∧
    (∀ (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ), (∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 3 P' r) → (∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 2 lam r) →
      (∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) → (∀ t x, T0 < t → lam (Gowdy.pt t (x + L)) = lam (Gowdy.pt t x)) →
      Obeys i₀ Φ N (Gowdy.gowdy P P' lam) 0 (Gowdy.base ⁻¹' Gowdy.late T0) → T0 < τ₀ → InTable P P' τ₀ τ₁ → ∃ x, FollowsVacuum T L f V M x P P' τ₀ τ₁) ∧
    ∀ (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (x : ∀ ħ, HN (M ħ + 1)), (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) →
      (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
      InTable P P' τ₀ τ₁ → FollowsVacuum T L f V M x P P' τ₀ τ₁ → LawPair i₀ Φ N L P P' {r | r 0 ∈ Ioo τ₀ τ₁} := by
  obtain ⟨f, V, M, h1, h2, h3, ev, on⟩ := rootIIVacuum T L hL
  have open0 : ∀ J : Set ℝ, IsOpen J → IsOpen {r : Coord 2 | r 0 ∈ J} := fun J hJ => hJ.preimage (continuous_apply (0 : Fin 2))
  refine ⟨f, V, M, h1, h2, h3, fun P P' lam T0 τ₀ τ₁ a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_, fun P P' τ₀ τ₁ x a1 a2 a3 a4 a5 a6 => ?_⟩
  · refine ev P P' lam T0 τ₀ τ₁ a1 a2 a3 a4 a5 a6 ((h.gowdy_iff ?_ (fun r hr => (a1 r hr).of_le (by norm_num)) (fun r hr => (a2 r hr).of_le (by norm_num)) a3).1 a7) a8 a9
    exact open0 (Ioi T0) isOpen_Ioi
  · obtain ⟨lam, b1, b2, b3⟩ := on P P' τ₀ τ₁ x a1 a2 a3 a4 a5 a6
    exact ⟨lam, b1, b2, (h.gowdy_iff (open0 _ isOpen_Ioo) a1 a2 b1).2 b3⟩

end RH.OneThread
