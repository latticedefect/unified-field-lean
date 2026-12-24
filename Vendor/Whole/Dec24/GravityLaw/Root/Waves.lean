import Vendor.Whole.Dec24.GravityLaw.WaveBasis
import Vendor.Whole.Dec24.GravityLaw.DeWittWave

/-!
# Every Wheeler–DeWitt solution with the wall condition is made of Hecke waves

`IsTableFn f`: `f` is smooth on the whole half-plane, odd under the reflections in the walls, and `f`, its gradient and its Laplacian are
square-integrable on the table.

* `eigen_waves`: in a Hilbert basis of Hecke waves, a function with `IsTableFn` that is an eigenfunction of the hyperbolic Laplacian with eigenvalue `μ` is a finite combination of the waves
  with `s_j(1 − s_j) = μ`: there are finitely many such `j`, the other coefficients vanish, and the class of `f` is the finite sum.
* `wdw_waves`: a separated solution `R(s) ψ(z)` of the Wheeler–DeWitt equation on the nappe whose angular part has
  `IsTableFn` has a radial part that solves the radial equation of some `μ`, and its angular part is a finite combination of the
  Hecke waves of eigenvalue `μ`.

On the proof path: the separated solutions of the quantum constraint with `IsTableFn` are the Hecke waves, not only some of them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open MeasureTheory Set UpperHalfPlane RH.BilliardBound RH.GravityLaw.WaveBasis

open RH.Paths.Scattering (hypLap)
open RH.WallLattice (betaVec)

/-- **An eigenfunction of the Laplacian with `IsTableFn` is a finite combination of Hecke waves of its eigenvalue.** -/
theorem eigen_waves {ι : Type} {b : HilbertBasis ι ℂ H} {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
    (hb : IsWaveBasis b ψ s lam) {f : ℂ → ℂ} (hf : IsTableFn f) {μ : ℂ} (he : ∀ z : ℍ, hypLap f z = μ * f z) :
    {j | s j * (1 - s j) = μ}.Finite ∧
    (∀ j, s j * (1 - s j) ≠ μ → b.repr (hf.memLp.toLp _) j = 0) ∧
    ∃ S : Finset ι, (∀ j ∈ S, s j * (1 - s j) = μ) ∧
      hf.memLp.toLp (fun z : ℍ => f z) = ∑ j ∈ S, b.repr (hf.memLp.toLp _) j • b j := by
  have hev := (wave_spectral_theorem hb).2.1
  -- the coefficients
  have hl : hf.memLp_lap.toLp (fun z : ℍ => hypLap f z) = μ • hf.memLp.toLp (fun z : ℍ => f z) := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => by simp [he z])
  have hc : ∀ j, (s j * (1 - s j) - μ) * b.repr (hf.memLp.toLp _) j = 0 := fun j => by
    have h1 := lap_coeff hb hf j
    rw [hl, map_smul] at h1
    have h2 : (μ • b.repr (hf.memLp.toLp fun z : ℍ => f z)) j = μ * b.repr (hf.memLp.toLp fun z : ℍ => f z) j := rfl
    rw [h2] at h1
    linear_combination -h1
  have hz : ∀ j, s j * (1 - s j) ≠ μ → b.repr (hf.memLp.toLp _) j = 0 := fun j hj =>
    (mul_eq_zero.1 (hc j)).resolve_left (sub_ne_zero.2 hj)
  -- finitely many `j`
  have hfin : {j | s j * (1 - s j) = μ}.Finite := by
    refine (finite_im_le hb (‖μ‖ + 1)).subset fun j (hj : s j * (1 - s j) = μ) => ?_
    show |(s j).im| ≤ ‖μ‖ + 1
    have h1 : ((1 / 4 + (s j).im ^ 2 : ℝ) : ℂ) = μ := (hev j).symm.trans hj
    have h2 : 1 / 4 + (s j).im ^ 2 ≤ ‖μ‖ := by
      have := congrArg norm h1
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
      exact this.le
    nlinarith [abs_nonneg (s j).im, sq_abs (s j).im, norm_nonneg μ]
  refine ⟨hfin, hz, hfin.toFinset, fun j hj => hfin.mem_toFinset.1 hj, ?_⟩
  refine ((b.hasSum_repr (hf.memLp.toLp _)).unique (hasSum_sum_of_ne_finset_zero fun j hj => ?_))
  rw [hz j fun h => hj (hfin.mem_toFinset.2 h), zero_smul]

/-- **A separated solution of the Wheeler–DeWitt equation whose angular part has `IsTableFn` is made of Hecke waves.** Let `F(s, x, y) =
R(s) ψ(x + iy)` be `C²` on the nappe and solve the Wheeler–DeWitt equation there, with `R` and `ψ` not identically zero, and let
`ψ` have `IsTableFn`. Then for some `μ` the radial part solves
the radial equation of `μ`, and the class of `ψ` in `L²` of the tile is a finite combination of the Hecke waves of any Hilbert
basis with `s_j(1 − s_j) = μ`. -/
theorem wdw_waves {ι : Type} {b : HilbertBasis ι ℂ H} {ψw : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
    (hb : IsWaveBasis b ψw s lam) {F : Coord 3 → ℂ} {R : ℝ → ℂ} {ψ : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F DeWittWave.nappe)
    (h : ∀ t x y : ℝ, 0 < t → 0 < y → F (betaVec t x y) = R t * ψ (x + y * Complex.I))
    (hR : ∃ t : ℝ, 0 < t ∧ R t ≠ 0) (hψ : ∃ z ∈ upper, ψ z ≠ 0) (hT : IsTableFn ψ)
    (hW : ∀ v ∈ DeWittWave.nappe, DeWittWave.wdwOp F v = 0) :
    ∃ μ : ℂ, DeWittWave.RadialEq μ R ∧ {j | s j * (1 - s j) = μ}.Finite ∧
      ∃ S : Finset ι, (∀ j ∈ S, s j * (1 - s j) = μ) ∧
        hT.memLp.toLp (fun z : ℍ => ψ z) = ∑ j ∈ S, b.repr (hT.memLp.toLp _) j • b j := by
  obtain ⟨μ, hμ, hrad⟩ := (DeWittWave.separation hF h hR hψ).1 hW
  obtain ⟨h1, -, h3⟩ := eigen_waves hb hT (μ := μ) fun z => hμ z (show (0 : ℝ) < (z : ℂ).im from z.im_pos)
  exact ⟨μ, hrad, h1, h3⟩

end RH.GravityLaw.Root
