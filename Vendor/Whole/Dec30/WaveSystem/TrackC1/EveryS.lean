import Vendor.Whole.Dec30.WaveSystem.TrackC1.Continued
import Vendor.Whole.Dec30.WaveSystem.TrackA.JointContinuity

/-!
# The continued Eisenstein series is a Laplace eigenfunction at every `s ∉ {0, ½, 1}`

Track C1 of the wave system, target 3: `Continued.lean`'s reduction, with its hypothesis supplied by Track A.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec30/WaveSystem/TrackA/JointContinuity.lean` | `RH.WaveSystem.TrackA.continuousOn_eisStar₂` | `(z, s) ↦ E*(z, s)` is continuous on `ℍ × (ℂ \ {0, ½, 1})` |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/ConstantTerm.lean` | `isOpen_punctured`, `isPreconnected_punctured` | `ℂ \ {0, ½, 1}` is open and preconnected |
| `TrackC1/Continued.lean` | `opk_eisStar_of`, `lap1_eisStar_of`, `contDiffOn_eisStar_of`, `lap1_eisCont_of` | the reduction from joint continuity |
| `Vendor/Nov01/Scattering.lean` | `archimedean_floor_vendored` | `casimir (½ + iτ) = τ² + ¼` |

**Here.** For every `s ∉ {0, ½, 1}` and every smooth kernel profile `k`:
* `opk_eisStar`: `opk k E*(·, s) = hsel k s · E*(·, s)`;
* **`lap1_eisStar`**, **`lap1_eisCont`**: `ΔE*(·, s) = s(1 − s) E*(·, s)` and `ΔE(·, s) = s(1 − s) E(·, s)`, `E = E*/Λ(2s)` the
  continued series `RH.WaveSystem.eisCont` (where `Λ(2s) = 0` Lean's `eisCont` is `0` and the equation is `0 = 0`);
* `contDiffOn_eisStar`: `z ↦ E*(z, s)` is smooth on `ℍ`;
* **`lap1_eisCont_line`**: on the critical line, `ΔE(·, ½ + it) = (¼ + t²) E(·, ½ + it)` for every `t ≠ 0`.

**What it teaches.** The continuation of the lattice sum by Riemann's theta method and its continuity in the point are all it takes
to carry the Laplace equation from `Re s > 1` to the whole plane: on the critical line `E(·, ½ + it)` is a generalised eigenfunction
of the Laplacian at `¼ + t²`, the bottom of the continuous spectrum being `t = 0`.

**What is not here.** `s = ½`: Track A's joint continuity stops short of it (it needs `(y, s) ↦ Λ_ct(y, s)` continuous at `s = ½`);
with it, `lap1_eisCont_of` on `U = ℂ \ {0, 1}` (`isPreconnected_compl_zero_one`) gives `s = ½` too.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC1

open UpperHalfPlane Set RH.GravityLaw.ClassicalLimit
open RH.BilliardBound (upper)
open RH.GravityLaw.ManyPoints (lap1)
open RH.Paths.Scattering (eisStar)
open RH.WaveSystem (eisCont)
open RH.WaveSystem.TrackA (continuousOn_eisStar₂ isOpen_punctured isPreconnected_punctured)

theorem mem_punctured_iff (s : ℂ) : s ∈ (({0, 1 / 2, 1} : Set ℂ)ᶜ) ↔ s ≠ 0 ∧ s ≠ 1 / 2 ∧ s ≠ 1 := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]

theorem punctured_ne (s : ℂ) (hs : s ∈ (({0, 1 / 2, 1} : Set ℂ)ᶜ)) : s ≠ 0 ∧ s ≠ 1 :=
  ⟨((mem_punctured_iff s).1 hs).1, ((mem_punctured_iff s).1 hs).2.2⟩

theorem two_mem_punctured : (2 : ℂ) ∈ (({0, 1 / 2, 1} : Set ℂ)ᶜ) := by
  rw [mem_punctured_iff]; norm_num

/-- **The point-pair eigen-equation of `E*(·, s)` at every `s ∉ {0, ½, 1}`.** -/
theorem opk_eisStar {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) (z : ℍ) :
    opk k (fun w => eisStar w s) z = hsel k s * eisStar z s :=
  opk_eisStar_of isOpen_punctured isPreconnected_punctured punctured_ne two_mem_punctured (by norm_num)
    continuousOn_eisStar₂ hk ((mem_punctured_iff s).2 ⟨h0, h12, h1⟩) z

/-- **`ΔE*(·, s) = s(1 − s) E*(·, s)` at every `s ∉ {0, ½, 1}`.** -/
theorem lap1_eisStar {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) (z : ℍ) :
    lap1 (fun w => eisStar w s) z = s * (1 - s) * eisStar z s :=
  lap1_eisStar_of isOpen_punctured isPreconnected_punctured punctured_ne two_mem_punctured (by norm_num)
    continuousOn_eisStar₂ ((mem_punctured_iff s).2 ⟨h0, h12, h1⟩) z

/-- **`z ↦ E*(z, s)` is smooth on the half plane**, `s ∉ {0, ½, 1}`. -/
theorem contDiffOn_eisStar {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) (n : ℕ) :
    ContDiffOn ℝ n (fun w : ℂ => eisStar (ofComplex w) s) upper :=
  contDiffOn_eisStar_of isOpen_punctured isPreconnected_punctured punctured_ne two_mem_punctured (by norm_num)
    continuousOn_eisStar₂ ((mem_punctured_iff s).2 ⟨h0, h12, h1⟩) n

/-- **The continued Eisenstein series: `ΔE(·, s) = s(1 − s) E(·, s)` at every `s ∉ {0, ½, 1}`.** -/
theorem lap1_eisCont {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) (z : ℍ) :
    lap1 (fun w => eisCont w s) z = s * (1 - s) * eisCont z s :=
  lap1_eisCont_of isOpen_punctured isPreconnected_punctured punctured_ne two_mem_punctured (by norm_num)
    continuousOn_eisStar₂ ((mem_punctured_iff s).2 ⟨h0, h12, h1⟩) z

/-- **On the critical line**: `ΔE(·, ½ + it) = (¼ + t²) E(·, ½ + it)` for every `t ≠ 0`. -/
theorem lap1_eisCont_line {t : ℝ} (ht : t ≠ 0) (z : ℍ) :
    lap1 (fun w => eisCont w (1 / 2 + t * Complex.I)) z =
      ((t ^ 2 + 1 / 4 : ℝ) : ℂ) * eisCont z (1 / 2 + t * Complex.I) :=
  lap1_eisCont_line_of continuousOn_eisStar₂ ht z

end RH.WaveSystem.TrackC1
