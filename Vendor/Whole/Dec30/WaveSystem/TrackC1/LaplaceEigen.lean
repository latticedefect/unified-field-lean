import Vendor.Whole.Dec30.WaveSystem.TrackC1.SelbergEigen
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Moebius

/-!
# The lattice Eisenstein series is an eigenfunction of the Laplacian

Track C1 of the wave system, target 2: **`ΔE(·, s) = s(1 − s) E(·, s)` for `Re s > 1`**, the statement `hypLap_eisensteinE`
that `Vendor/Nov01/Scattering.lean` lists as open (`intake/raw/plans_2026-11-01/scattering/Scattering.lean:1046`, cut there).

**Tree hits used by name** (beyond those of `SelbergEigen.lean`):

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Kernel.lean` | `Prof`, `Phi`, `D`, `good_Phi` | a smooth profile cut at `1/100`; `Phi k (z, w) = k(uu z w)`; the profile `D k` of the Laplacian of the kernel |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Operator.lean` | `Lh_op` | `Lh (op (Phi k) F) z = op (Phi (D k)) F z` for locally integrable `F` |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Joint.lean` | `hypLap_eq_Lh` | `hypLap ψ z = −Lh ψ z` |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Laplacian.lean` | `hypLap_smul` | `hypLap (c · f) z = c · hypLap f z` |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Family.lean` | `kap`, `A`, `A_eq`, `op_kap_tendsto`, `M0_pos`, `op_Phi` | the shrinking kernels `kap t`, `op (Phi (kap t)) F z → M0 · F z` as `t → 0`, `M0 > 0` |
| `Vendor/Whole/Dec24/GravityLaw/ManyPoints/Moebius.lean` | `hypLap_congr` | `hypLap` at a point of `ℍ` depends only on the function on `ℍ` |
| `Vendor/Whole/Dec21/BilliardBound/Smoothing.lean` | `op`, `LocInt`, `op_contDiffOn` | the smoothing operator and its smoothness |
| `Vendor/Whole/Dec21/BilliardBound/Laplace.lean` | `Lh`, `locInt_of_continuous` | `Lh ψ z = (Im z)² (ψ_xx + ψ_yy)` |
| `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/PointPair.lean` | `opk_I_cpow`, `opk_im_cpow`, `continuous_im_cpow` | `opk k (Im ·)^s I = hsel k s` |
| `Vendor/Nov01/Scattering.lean` | `hypLap_constantTerm_vendored` | `hypLap (y^s) = casimir s · y^s` |
| `Definitions/Def_RH_Thesis_GraphCasimir.lean` | `RH.Thesis.GraphCasimir.casimir` | `casimir s = s(1 − s)` |

**The argument, no derivative of a lattice sum.** Let `F` be continuous on `ℍ` with `opk k F = hsel k s · F` for every smooth
profile `k`. Smoothing by `k` and then taking the Laplacian is smoothing by `D k` (`Lh_op`), so
`hsel k s · ΔF = −hsel (D k) s · F`. The same for `y^s`, whose Laplacian is known, gives `hsel (D k) s = −s(1 − s) hsel k s`.
For small `t` the kernel `kap t` is close to `M0` times the identity (`op_kap_tendsto`), so `hsel (kap t) s ≠ 0`, and
`ΔF = s(1 − s) F`. The same smoothing makes `F` of class `C^∞`.

* `hypLap_of_opk`, `contDiffOn_of_opk`: the general statement, for any `s`.
* **`hypLap_eisensteinE`**, `hypLap_eisensteinE'`: `hypLap (eisensteinE s) z = casimir s · eisensteinE s z = s(1 − s) eisensteinE s z`,
  `Re s > 1`, `Im z > 0`.
* `contDiffOn_eisensteinE`: `E(·, s)` is smooth on `ℍ`, `Re s > 1`.

**What it teaches.** The Laplacian is never applied to the lattice sum: it is read off the point-pair operators, which the sum
diagonalises term by term, with the one number `hsel k s` that only `s` decides. A function that every point-pair operator scales
like `y^s` has the Laplace eigenvalue of `y^s`.

**What is not here.** `Re s ≤ 1`: `Continued.lean` (holomorphy of `s ↦ opk k E*(·, s)`, the identity theorem) and `EveryS.lean`
(with Track A's joint continuity) apply `hypLap_of_opk` to the continued series at every `s ∉ {0, ½, 1}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC1

open scoped Topology Real MatrixGroups ContDiff
open UpperHalfPlane MeasureTheory Set Filter RH.GravityLaw.ClassicalLimit
open RH.BilliardBound (uu op LocInt locInt_of_continuous upper Lh op_contDiffOn)
open RH.GravityLaw.WaveBasis (Prof Phi D kap M0 M0_pos A A_eq op_kap_tendsto op_Phi good_Phi)
open RH.Paths.Scattering (hypLap eisensteinE)
open RH.Thesis.GraphCasimir (casimir)

/-! ## 1. Profiles and the operator `op (Phi k)` -/

/-- A smooth profile is a kernel profile of the point-pair calculus. -/
theorem prf_of_prof (k : Prof) : Prf k.f (1 / 100) := ⟨k.cut.1, k.cut.2⟩

theorem op_Phi_coe (k : Prof) (F : ℍ → ℂ) (z : ℍ) : op (Phi k) F z = opk k.f F z := by
  rw [op_Phi]; rfl

/-- **Some smooth profile has a nonzero transform at `s`**: the shrinking kernels `kap t` tend to `M0 > 0` times the identity. -/
theorem exists_hsel_ne (s : ℂ) : ∃ k : Prof, hsel k.f s ≠ 0 := by
  have h := op_kap_tendsto (continuous_im_cpow s) UpperHalfPlane.I
  have hI : ((UpperHalfPlane.I.im : ℝ) : ℂ) ^ s = 1 := by simp
  rw [hI, mul_one] at h
  have hM : (M0 : ℂ) ≠ 0 := by exact_mod_cast M0_pos.ne'
  obtain ⟨t, ht0, ht⟩ := ((h.eventually_ne hM).and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  refine ⟨kap t ht, ?_⟩
  rw [← opk_I_cpow (prf_of_prof (kap t ht)) s, ← op_Phi_coe, ← A_eq _ _ ht]
  exact ht0

/-! ## 2. Point-pair eigenfunctions are Laplace eigenfunctions -/

/-- The equation of a point-pair eigenfunction after the Laplacian: `hsel k s · ΔF = −hsel (D k) s · F`. -/
theorem hsel_hypLap {F : ℂ → ℂ} {s : ℂ} (hc : Continuous fun w : ℍ => F w)
    (he : ∀ (k : Prof) (z : ℍ), opk k.f (fun w : ℍ => F w) z = hsel k.f s * F z) (k : Prof) (z : ℍ) :
    hsel k.f s * hypLap F z = -(hsel (D k).f s * F z) := by
  have hEq : EqOn (op (Phi k) fun w : ℍ => F w) (fun x => hsel k.f s * F x) upper := by
    intro x hx
    have := he k ⟨x, hx⟩
    rw [← op_Phi_coe] at this
    exact this
  have h1 := RH.GravityLaw.ManyPoints.hypLap_congr hEq z
  rw [RH.GravityLaw.WaveBasis.hypLap_smul] at h1
  rw [← h1, RH.GravityLaw.WaveBasis.hypLap_eq_Lh, RH.GravityLaw.WaveBasis.Lh_op k (locInt_of_continuous hc),
    op_Phi_coe, he]

/-- `hsel (D k) s = −s(1 − s) hsel k s`. -/
theorem hsel_D (k : Prof) (s : ℂ) : hsel (D k).f s = -(casimir s * hsel k.f s) := by
  have h := hsel_hypLap (F := fun x : ℂ => (x.im : ℂ) ^ s) (s := s) (continuous_im_cpow s)
    (fun k z => opk_im_cpow (prf_of_prof k) s z) k UpperHalfPlane.I
  have hL : hypLap (fun x : ℂ => (x.im : ℂ) ^ s) UpperHalfPlane.I = casimir s * ((UpperHalfPlane.I : ℂ).im : ℂ) ^ s := by
    have h2 := RH.Paths.Scattering.hypLap_constantTerm_vendored s 1 0 (z := (UpperHalfPlane.I : ℂ)) UpperHalfPlane.I.im_pos
    simpa using h2
  rw [hL] at h
  have hI : (((UpperHalfPlane.I : ℂ).im : ℝ) : ℂ) ^ s = 1 := by simp
  rw [hI] at h
  linear_combination h

/-- **A continuous function on `ℍ` that every point-pair operator scales by `hsel k s` is a Laplace eigenfunction**, with the
eigenvalue `s(1 − s)` of `y^s`. -/
theorem hypLap_of_opk {F : ℂ → ℂ} {s : ℂ} (hc : Continuous fun w : ℍ => F w)
    (he : ∀ (k : Prof) (z : ℍ), opk k.f (fun w : ℍ => F w) z = hsel k.f s * F z) (z : ℍ) :
    hypLap F z = casimir s * F z := by
  obtain ⟨k, hk⟩ := exists_hsel_ne s
  have h := hsel_hypLap hc he k z
  rw [hsel_D] at h
  refine mul_left_cancel₀ hk ?_
  linear_combination h

/-- **The same function is smooth on the half plane.** -/
theorem contDiffOn_of_opk {F : ℂ → ℂ} {s : ℂ} (hc : Continuous fun w : ℍ => F w)
    (he : ∀ (k : Prof) (z : ℍ), opk k.f (fun w : ℍ => F w) z = hsel k.f s * F z) (n : ℕ) :
    ContDiffOn ℝ n F upper := by
  obtain ⟨k, hk⟩ := exists_hsel_ne s
  have h1 : ContDiffOn ℝ n (fun x => (hsel k.f s)⁻¹ * op (Phi k) (fun w : ℍ => F w) x) upper :=
    contDiffOn_const.mul (op_contDiffOn (locInt_of_continuous hc) n (good_Phi k))
  refine h1.congr fun x hx => ?_
  have := he k ⟨x, hx⟩
  rw [← op_Phi_coe] at this
  show F x = (hsel k.f s)⁻¹ * op (Phi k) (fun w : ℍ => F w) x
  rw [show op (Phi k) (fun w : ℍ => F w) x = hsel k.f s * F x from this, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

/-! ## 3. The Eisenstein series -/

/-- **The lattice Eisenstein series is an eigenfunction of the hyperbolic Laplacian**: for `Re s > 1` and `Im z > 0`,
`ΔE(z, s) = s(1 − s) E(z, s)`, `Δ = −y²(∂ₓ² + ∂ᵧ²)`. The statement cut from `Vendor/Nov01/Scattering.lean` as open. -/
theorem hypLap_eisensteinE {s : ℂ} (hs : 1 < s.re) {z : ℂ} (hz : 0 < z.im) :
    hypLap (eisensteinE s) z = casimir s * eisensteinE s z :=
  hypLap_of_opk (F := eisensteinE s) (continuous_eisensteinE hs)
    (fun k w => opk_eisensteinE (prf_of_prof k) hs w) ⟨z, hz⟩

theorem hypLap_eisensteinE' {s : ℂ} (hs : 1 < s.re) {z : ℂ} (hz : 0 < z.im) :
    hypLap (fun w => eisensteinE s w) z = s * (1 - s) * eisensteinE s z :=
  hypLap_eisensteinE hs hz

/-- **`E(·, s)` is smooth on the half plane**, `Re s > 1`. -/
theorem contDiffOn_eisensteinE {s : ℂ} (hs : 1 < s.re) (n : ℕ) : ContDiffOn ℝ n (eisensteinE s) upper :=
  contDiffOn_of_opk (F := eisensteinE s) (continuous_eisensteinE hs) (fun k w => opk_eisensteinE (prf_of_prof k) hs w) n

end RH.WaveSystem.TrackC1
