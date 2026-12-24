import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Laplacian

/-!
# The Hecke waves are a complete set on Hartnoll–Yang's table

On `H = L²(tile)`, the square-integrable functions of the table for the hyperbolic area:

* `waves_span` (in `WaveBasis.Basis`): the classes of the Hecke waves span a dense subspace.
* `exists_waveBasis`: there is a Hilbert basis `b_0, b_1, …` of `H` made of Hecke waves `ψ_j`, of parameter
  `s_j = ½ + i r_j` and Hecke eigenvalues `lam_j(p)`, and `|r_j| → ∞`.
* `wave_spectral_theorem`: for every such basis, the closure of the Laplacian `−y²Δ` on the smooth odd automorphic
  functions of finite energy with square-integrable Laplacian is the self-adjoint operator `∑ s_j(1 − s_j) c_j b_j`; the
  same holds for the functions that only vanish on the walls; every Hecke operator is `∑ lam_j(p) c_j b_j`; and only
  finitely many `j` have `|r_j| ≤ T`.

On the proof path: near a spacelike singularity Einstein's equations at a point of space are the motion on this table, and
its Wheeler–DeWitt operator is this Laplacian. These theorems give the quantum theory of that motion its Hilbert space, its
self-adjoint operator and its complete set of states, each a wave with Hecke eigenvalues at every prime.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveBasis

open MeasureTheory Set UpperHalfPlane Topology Filter RH.BilliardBound

open RH.Paths.Scattering (hypLap)

/-- **A Hilbert basis of Hecke waves**, indexed by `ℕ`: each `b_j` is the class on the tile of a Hecke wave `ψ_j` with
`−y²Δψ_j = s_j(1 − s_j) ψ_j`, `Re s_j = ½`, `T_p b_j = lam_j(p) b_j` for every prime `p`, and `|Im s_j| → ∞`. -/
theorem exists_waveBasis : ∃ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    IsWaveBasis b ψ s lam ∧ (∀ j, (s j).re = 1 / 2) ∧
    (∀ j (z : ℍ), hypLap (ψ j) z = s j * (1 - s j) * ψ j z) ∧
    (∀ (p : ℕ) [Fact p.Prime] (j : ℕ), Hop p (b j) = lam j p • b j) ∧
    Tendsto (fun j => |(s j).im|) atTop atTop := by
  obtain ⟨b, ψ, s, lam, hb, -, -⟩ := exists_waveBasis_joint
  refine ⟨b, ψ, s, lam, hb, fun j => (hb j).wave.half, fun j z => ?_, fun p _ j => Hop_basis hb p j, ?_⟩
  · rw [(hb j).wave.lap z, RH.SelbergHalf.lap]
    norm_num
  · have h := tendsto_im hb
    rwa [Nat.cofinite_eq_atTop] at h

/-- **The spectral theorem of the table**, for any Hilbert basis `b` of Hecke waves: the coefficients of `hypLap f` are
`s_j(1 − s_j)` times those of `f`; the Laplacian on the odd automorphic functions, and on the functions that vanish on the
walls, is closable with closure `diagOp b (¼ + (Im s_j)²)`, which is self-adjoint; every Hecke operator is diagonal; and
finitely many `j` have `|Im s_j| ≤ T`. -/
theorem wave_spectral_theorem {ι : Type} {b : HilbertBasis ι ℂ H} {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
    (hb : IsWaveBasis b ψ s lam) :
    (∀ (f : ℂ → ℂ) (hf : IsTableFn f) (j : ι),
      b.repr (hf.memLp_lap.toLp _) j = s j * (1 - s j) * b.repr (hf.memLp.toLp _) j) ∧
    (∀ j, s j * (1 - s j) = ((1 / 4 + (s j).im ^ 2 : ℝ) : ℂ)) ∧
    IsSelfAdjoint (diagOp b fun j => 1 / 4 + (s j).im ^ 2) ∧
    (lapOpOdd.IsClosable ∧ lapOpOdd.closure = diagOp b fun j => 1 / 4 + (s j).im ^ 2) ∧
    (lapOp.IsClosable ∧ lapOp.closure = diagOp b fun j => 1 / 4 + (s j).im ^ 2) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f : H), HasSum (fun j => (lam j p * b.repr f j) • b j) (Hop p f)) ∧
    ∀ T : ℝ, {j | |(s j).im| ≤ T}.Finite := by
  refine ⟨fun f hf j => lap_coeff hb hf j, fun j => ?_, diagOp_isSelfAdjoint _ _, closure_lapOpOdd hb, closure_lapOp hb,
    fun p _ f => Hop_hasSum hb p f, finite_im_le hb⟩
  rw [← lap_eq (hb j).wave, RH.SelbergHalf.lap]
  norm_num

end RH.GravityLaw.WaveBasis
