-- MOVED from intake/raw/scratch_2026-11-07/work_kappa/KappaCandidates.lean. Changes on the way in:
-- * the imports are the built modules; the scratch import `KappaRHr` is the tree's `RH.Bridge.KappaRH` (its definitions and
--   `visible_on_line_of_κf`);
-- * the file's own `xi` is the tree's `RH.Thesis.Xi.xi`, which has the same definition, so that its two statements left with
--   `sorry` are theorems here: `xi_conj` is `RH.Thesis.Xi.xi_conj`, and `riemannHypothesis_iff_xi` is
--   `RH.Hub.leaf_iff_mathlibRH` with `RH.ConnectLeeYang.XiHub.leaf_iff_xi_zeros_on_line`;
-- * its third `sorry`, the converse `kappaXi_of_riemannHypothesis_simple`, is left out (it stays in the source file);
-- * the `#print axioms` lines are dropped. No `sorry` is left.
import Mathlib
import Theorems.Thm_RH_Bridge_KappaRH_visible_on_line_of_κf
import Definitions.Def_RH_SymmetricLevels_SymmetricLevelTower
import Theorems.Thm_RH_SymmetricLevels_riemannHypothesis_of_symmetricLevels
import Theorems.Thm_RH_Thesis_Xi_xi_conj
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Vendor.Whole.Nov01.ConnectLeeyang.XiHub

noncomputable section
open Filter Topology Complex
open scoped Real

/-! ## A. Tower form: `PreTower`, `KappaOne`, `riemannHypothesis_of_kappaOne` -/

namespace RH.Bridge.KappaRH
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.VisibleZeros
  RH.Bridge.BrandtTower RH.Bridge.SymmetricLevels
open RH.PhotonSector RH.PhotonRenorm

/-- PROVED. A symmetric tower before its zeros are located: `SymmetricLevelTower` minus `visible_on_line`,
plus entireness and non-vanishing of each level. (Sealed `RH.SymmetricLevels.SymmetricLevelTower`, with
`regularizedL` in place of OpenAI's `HeckeReciprocal.regularizedL η₀`.) -/
structure PreTower where
  Ξ : ℕ → ℂ → ℂ
  analytic : ∀ k, DifferentiableOn ℂ (Ξ k) U
  sym : ∀ k s, Ξ k (1 - s) = Ξ k s
  real_coeffs : ∀ k s, Ξ k (starRingEnd ℂ s) = starRingEnd ℂ (Ξ k s)
  g : ℂ → ℂ
  g_analytic : DifferentiableOn ℂ g U
  g_ne : ∀ s ∈ U, g s ≠ 0
  converges : TendstoLocallyUniformlyOn Ξ
    (fun s => g s * (regularizedL s * E s)) atTop U
  H : ℕ → ℝ
  H_tendsto : Tendsto H atTop atTop
  entire : ∀ k, Differentiable ℂ (Ξ k)
  nonzero : ∀ k, ∃ s, Ξ k s ≠ 0

def PreTower.toSymmetricLevelTower (P : PreTower)
    (hvis : ∀ k s, |s.im| < P.H k → P.Ξ k s = 0 → s.re = 1 / 2) :
    RH.SymmetricLevels.SymmetricLevelTower where
  Ξ := P.Ξ
  analytic := P.analytic
  sym := P.sym
  real_coeffs := P.real_coeffs
  g := P.g
  g_analytic := P.g_analytic
  g_ne := P.g_ne
  converges := P.converges
  H := P.H
  H_tendsto := P.H_tendsto
  visible_on_line := hvis

lemma PreTower.partner (P : PreTower) (k : ℕ) {s : ℂ} (hs : P.Ξ k s = 0) :
    P.Ξ k (1 - starRingEnd ℂ s) = 0 := by
  have h2 : P.Ξ k (starRingEnd ℂ s) = 0 := by rw [P.real_coeffs, hs, map_zero]
  rw [P.sym, h2]

/-- PROVED (statement).  The per-level kappa certificate. RH-strength level by level: see the report. -/
def KappaOne (P : PreTower) (k : ℕ) : Prop :=
  ∃ (a b : ℝ) (m : ℕ) (Φ : Fin m → ℂ → ℂ) (G : (Fin m → ℂ) →ₗ[ℂ] ℂ),
    a ≤ b ∧
    (∀ s ∈ bdry (llc a (P.H k)) (urc b (P.H k)), P.Ξ k s ≠ 0) ∧
    (∀ i, Differentiable ℂ (Φ i)) ∧
    (∀ ρ ∈ zerosΞf (P.Ξ k) (P.entire k) (P.nonzero k) a b (P.H k), analyticOrderNatAt (P.Ξ k) ρ = 1) ∧
    (∀ s : ℂ, |s.im| < P.H k → P.Ξ k s = 0 → a ≤ s.re ∧ s.re ≤ b) ∧
    LinearIndependent ℂ
      (Sum.elim
        (fun s : {x // x ∈ zerosΞf (P.Ξ k) (P.entire k) (P.nonzero k) a b (P.H k)} => evLin Φ s.1)
        (fun _ : Unit => G)) ∧
    (∀ u v : Fin m → ℂ, ¬ NegPlaneG
      (fun u v => QΞf (P.Ξ k) a b (P.H k) (comb Φ u) (comb Φ v) - starRingEnd ℂ (G u) * G v) u v)

/-- PROVED. -/
theorem visible_on_line_of_kappaOne (P : PreTower) (k : ℕ) (h : KappaOne P k) :
    ∀ s : ℂ, |s.im| < P.H k → P.Ξ k s = 0 → s.re = 1 / 2 := by
  intro s hs hz
  by_cases hH : 0 ≤ P.H k
  · obtain ⟨a, b, m, Φ, G, hab, hbd, hΦ, hsimple, hstrip, hres, hκ⟩ := h
    exact visible_on_line_of_κf (P.Ξ k) Φ (fun _ hs => P.partner k hs) (P.entire k) (P.nonzero k)
      hab hH hbd hΦ hsimple hstrip G hres hκ s hs hz
  · exact absurd hs (not_lt.2 ((not_le.1 hH).le.trans (abs_nonneg _)))

def toTower_of_kappa (P : PreTower) (hκ : ∀ k, KappaOne P k) :
    RH.SymmetricLevels.SymmetricLevelTower :=
  P.toSymmetricLevelTower fun k => visible_on_line_of_kappaOne P k (hκ k)

/-- PROVED from the sealed OPEN statement `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels`
(axioms: that statement's `sorryAx`). -/
theorem riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k) : RiemannHypothesis :=
  RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels (toTower_of_kappa P hκ)

end RH.Bridge.KappaRH

/-! ## B. A level for Mathlib's zeta: the completed `ξ`, and what `LevelZeroSum ξ` needs -/

namespace RH.Bridge.KappaRH
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.VisibleZeros
  RH.Bridge.BrandtTower RH.Bridge.SymmetricLevels

/-- Riemann's entire `ξ(s) = ½ s (s − 1) Λ(s)`: the tree's `RH.Thesis.Xi.xi`, `ξ s = ½ s (s-1) Λ₀ s + ½`. -/
local notation "xi" => RH.Thesis.Xi.xi

/-- PROVED. -/
theorem xi_differentiable : Differentiable ℂ xi := by
  unfold RH.Thesis.Xi.xi
  have := differentiable_completedZeta₀
  fun_prop

/-- PROVED. -/
theorem xi_nonzero : ∃ s, xi s ≠ 0 := ⟨0, by simp [RH.Thesis.Xi.xi]⟩

/-- PROVED. `ξ(1 − s) = ξ(s)`. -/
theorem xi_symm (s : ℂ) : xi (1 - s) = xi s := by
  unfold RH.Thesis.Xi.xi
  rw [completedRiemannZeta₀_one_sub]; ring

/-- `ξ(s̄) = conj ξ(s)`: the tree's `RH.Thesis.Xi.xi_conj`. -/
theorem xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := RH.Thesis.Xi.xi_conj s

/-- PROVED from `xi_symm`, `xi_conj`. The partner property `visible_on_line_of_κf` needs. -/
theorem xi_hpartner : ∀ s, xi s = 0 → xi (1 - starRingEnd ℂ s) = 0 := by
  intro s hs
  have h2 : xi (starRingEnd ℂ s) = 0 := by rw [xi_conj, hs, map_zero]
  rw [xi_symm, h2]

/-- `ξ` has the zeros of `ζ` that are nontrivial: the dictionary to Mathlib's statement, from the tree's hub. -/
theorem riemannHypothesis_iff_xi :
    RiemannHypothesis ↔ ∀ s : ℂ, xi s = 0 → s.re = 1 / 2 :=
  RH.Hub.leaf_iff_mathlibRH.symm.trans RH.ConnectLeeYang.XiHub.leaf_iff_xi_zeros_on_line

/-- The `LevelZeroSum ξ` / κ hypothesis block at height `T₀` (this is `KappaOne` for the constant level `ξ`). -/
def KappaXi (T₀ : ℝ) : Prop :=
  ∃ (a b : ℝ) (m : ℕ) (Φ : Fin m → ℂ → ℂ) (G : (Fin m → ℂ) →ₗ[ℂ] ℂ),
    a ≤ b ∧
    (∀ s ∈ bdry (llc a T₀) (urc b T₀), xi s ≠ 0) ∧
    (∀ i, Differentiable ℂ (Φ i)) ∧
    (∀ ρ ∈ zerosΞf xi xi_differentiable xi_nonzero a b T₀, analyticOrderNatAt xi ρ = 1) ∧
    (∀ s : ℂ, |s.im| < T₀ → xi s = 0 → a ≤ s.re ∧ s.re ≤ b) ∧
    LinearIndependent ℂ
      (Sum.elim
        (fun s : {x // x ∈ zerosΞf xi xi_differentiable xi_nonzero a b T₀} => evLin Φ s.1)
        (fun _ : Unit => G)) ∧
    (∀ u v : Fin m → ℂ, ¬ NegPlaneG
      (fun u v => QΞf xi a b T₀ (comb Φ u) (comb Φ v) - starRingEnd ℂ (G u) * G v) u v)

/-- PROVED (modulo `xi_conj`). `LevelZeroSum ξ` is `levelZeroSumΞf xi ...`; with it, κ at height `T₀`
puts the zeros of `ξ` of height `< T₀` on the line. -/
theorem visible_on_line_of_kappaXi {T₀ : ℝ} (h : KappaXi T₀) :
    ∀ s : ℂ, |s.im| < T₀ → xi s = 0 → s.re = 1 / 2 := by
  intro s hs hz
  by_cases hH : 0 ≤ T₀
  · obtain ⟨a, b, m, Φ, G, hab, hbd, hΦ, hsimple, hstrip, hres, hκ⟩ := h
    exact visible_on_line_of_κf xi Φ xi_hpartner xi_differentiable xi_nonzero
      hab hH hbd hΦ hsimple hstrip G hres hκ s hs hz
  · exact absurd hs (not_lt.2 ((not_le.1 hH).le.trans (abs_nonneg _)))

/-- OPEN, RH-STRENGTH (and simple-zero strength, `hsimple`): κ at every height gives Mathlib's RH.
Follows from `visible_on_line_of_kappaXi` + `riemannHypothesis_iff_xi` (zero at any height lies below some `T₀`). -/
theorem riemannHypothesis_of_kappaXi (h : ∀ T₀ : ℝ, KappaXi T₀) : RiemannHypothesis := by
  rw [riemannHypothesis_iff_xi]
  intro s hz
  exact visible_on_line_of_kappaXi (h (|s.im| + 1)) s (by linarith [abs_nonneg s.im]) hz

end RH.Bridge.KappaRH
