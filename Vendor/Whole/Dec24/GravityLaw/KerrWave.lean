import Vendor.Whole.Dec24.GravityLaw.KerrWave.Static
import Vendor.Whole.Dec24.GravityLaw.KerrWave.Temperature

/-!
# The wave equation of the Kerr metric and `s(1 − s)`

The files of the folder `KerrWave`: the wave operator of the metric field whose quadratic form is `RH.QueensKerr.kerr`, computed from its Christoffel
symbols (`Contracted`); its separation (`Separation`); the six vector fields of the hidden conformal symmetry, with their brackets and
Casimirs (`Fields`, `Hidden`); the two temperatures
read off the near-region operator (`Temperature`); and the join with `RH.SelbergHalf.lap 2 s = s(1 − s)` (`Join`, `Static`).

`kerr_wave_casimir` states the main results for one metric field `g`, known only through its quadratic form.

On the proof path: the eigenvalue `s(1 − s)` of the record's waves is computed here from the Kerr metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrWave

open RH.GravityLaw.Horizon RH.KerrComplexTime
open RH.SelbergHalf (lap)

/-- **The Kerr metric gives `s(1 − s)`.** Let `g` be a symmetric metric field whose quadratic form is the tree's Kerr metric, `0 < M`,
`a ≠ 0`, `a² < M²`. Then
* outside the outer horizon `Σ □_g Φ = C Φ + Δ_{S²} Φ − (Σ + 2M(r + 2M)) ∂_t²Φ` for every `C²` function `Φ`, `C` being the Casimir of the
  first triple of the hidden conformal symmetry;
* the Casimirs of the two triples agree there on `C²` functions;
* for every complex `s` the nowhere zero function `weight M a s` satisfies `C Φ = −s(1 − s) Φ`;
* for every natural number `l` there is a solution of `□_g Φ = 0` with `C Φ = l(l + 1) Φ = −lap 2 (l + 1) Φ`, not zero in the exterior. -/
theorem kerr_wave_casimir {M a : ℝ} (h : SubExtremal M a) {g : MetricField 4} (hs : ∀ p, (g p).IsSymm)
    (hq : ∀ p v, quad g p v = RH.QueensKerr.kerr M a (p 1) (p 2) (v 0) (v 1) (v 2) (v 3)) :
    (∀ p ∈ kerrExterior M a, ∀ Φ : Coord 4 → ℂ, ContDiffAt ℝ 2 Φ p →
      (Sig a (p 1) (p 2) : ℂ) * waveOpC g Φ p =
        cas (cms1 M a) (cms0 M a) (cmsm M a) (fun u => Φ (slice (p 2) u)) ![p 0, p 1, p 3] + sphereOp Φ p -
          ((Sig a (p 1) (p 2) + 2 * M * (p 1 + 2 * M) : ℝ) : ℂ) * coordPartial 0 (coordPartial 0 Φ) p) ∧
    (∀ u ∈ outside M a, ∀ Φ : Coord 3 → ℂ, ContDiffAt ℝ 2 Φ u →
      cas (cms1 M a) (cms0 M a) (cmsm M a) Φ u = cas (cmsBar1 M a) (cmsBar0 M) (cmsBarm M a) Φ u) ∧
    (∀ s : ℂ, ∀ u ∈ outside M a, weight M a s u ≠ 0 ∧
      cas (cms1 M a) (cms0 M a) (cmsm M a) (weight M a s) u = -lap 2 s * weight M a s u) ∧
    ∀ l : ℕ, ∃ Φ : Coord 4 → ℂ, (∀ p ∈ kerrExterior M a, waveOpC g Φ p = 0) ∧ (∃ p ∈ kerrExterior M a, Φ p ≠ 0) ∧
      ∀ θ : ℝ, ∀ u ∈ outside M a, cas (cms1 M a) (cms0 M a) (cmsm M a) (fun v => Φ (slice θ v)) u =
        (l * (l + 1) : ℂ) * Φ (slice θ u) ∧ (l * (l + 1) : ℂ) = -lap 2 (l + 1) := by
  obtain rfl := eq_kerrBL_of_quad hs hq
  refine ⟨fun p hp Φ hΦ => sig_mul_waveOpC_eq_casimir h hp.1 hp.2 hΦ, fun u hu Φ hΦ => ?_, fun s u hu =>
    ⟨weight_ne_zero M a s u, (cas_weight h hu s).1⟩, fun l => ?_⟩
  · rw [cas_cms_eq_nearOp h hu hΦ, cas_cmsBar_eq_nearOp h hu hΦ]
  · obtain ⟨h1, h2, h3⟩ := staticWave_solves h l
    have e : (l * (l + 1) : ℂ) = -lap 2 (l + 1) := (casimir_eq_neg_lap_iff (l : ℂ) (l + 1)).2 (Or.inl rfl)
    refine ⟨staticWave M a l, fun p hp => h1 p ?_, h3, fun θ u hu => ⟨by rw [h2 θ u hu, e], e⟩⟩
    have hr : 0 < p 1 := by
      have h4 := h.D_pos; have h5 := h.mass; have h6 := hp.1
      unfold rp at h6; linarith
    exact ⟨(Sig_pos hr _ _).ne', (h.Del_pos hp.1).ne', hp.2⟩

end RH.GravityLaw.KerrWave
