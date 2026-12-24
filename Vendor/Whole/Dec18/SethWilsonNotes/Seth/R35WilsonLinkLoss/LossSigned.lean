import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossWilson

set_option autoImplicit false

open StatementsV3 YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

namespace R35.Loss

/-- Collapse a real signed sum in one common link. The zero matrix is
included in the quaternion polar decomposition. -/
theorem signed_trace {ι : Type*} (s : Finset ι) (c : ι → ℝ) (W : ι → SUN 2) :
    ∃ (r : ℝ) (V : SUN 2), 0 ≤ r ∧ ∀ g : SUN 2,
      (∑ i ∈ s, c i * halfReTr (g * W i)) = r * halfReTr (g * V) := by
  have hq : (∑ i ∈ s, (c i : ℂ) • (W i).1) ∈ quatSubspace := by
    refine quatSubspace.sum_mem fun i _ => ?_
    exact quatSubspace.smul_mem (c i) (sun2_coe_mem_quatSubspace (W i))
  obtain ⟨α,β,hmat⟩ := hq
  obtain ⟨V,hr,_,hV⟩ := quatMat_eq_norm_smul_sun2 α β
  refine ⟨_,V,hr,fun g => ?_⟩
  have he (a : ℝ) (U : SUN 2) :
      (Matrix.trace (g.1 * ((a : ℂ) • U.1))).re / 2 = a * halfReTr (g * U) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, ← coe_mul_SUN, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    unfold halfReTr
    ring
  simp_rw [← he]
  rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
    hmat, hV]

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

/-- Every term must use the same link linearly. The frame and amplitude
of each term may depend on the exterior. The square retains all cross terms. -/
theorem wilson_signed_loss {ι : Type*} (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (ρ : Fin 4) (s : Finset ι) (w : ι → ℝ) (F : ι → Ω → ℝ) {P : Ω → ℝ}
    (hf : ∀ i ∈ s, Continuous (F i)) (hp : Continuous P)
    (hF : ∀ i ∈ s, ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ g : SUN 2,
      F i (updateLink U x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U) :
    let κ := 6 * |β|
    let G := fun U => ∑ i ∈ s, w i * F i U
    3 * E β (fun U => G U ^ 2) ≤
      (1 + κ) * (3 + 2 * κ) * E β (fun U => (G U - P U) ^ 2) := by
  classical
  intro κ G
  have hc : Continuous G :=
    continuous_finsetSum _ fun i hi => continuous_const.mul (hf i hi)
  refine wilson_linear_loss hL β x ρ hc hp ?_ hP
  intro U
  have hrep (i : ι) : ∃ (a : ℝ) (V : SUN 2), ∀ g : SUN 2, i ∈ s →
      F i (updateLink U x ρ g) = a * halfReTr (g * V) := by
    by_cases hi : i ∈ s
    · obtain ⟨b,W,h⟩ := hF i hi U
      exact ⟨b,W,fun g _ => h g⟩
    exact ⟨0,1,fun _ h => (hi h).elim⟩
  choose a W hw using hrep
  obtain ⟨r,V,_,hr⟩ := signed_trace s (fun i => w i * a i) W
  refine ⟨r,V,fun g => ?_⟩
  rw [← hr]
  exact Finset.sum_congr rfl fun i hi => by rw [hw i g hi, mul_assoc]

end R35.Loss
