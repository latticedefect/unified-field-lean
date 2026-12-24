import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Equation
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Main
import Vendor.Whole.Dec24.GravityLaw.BianchiNine

/-!
# From Einstein's constraint to the Hecke waves, with the walls derived

`quantum_walls` puts the steps in one statement:

1. vacuum Bianchi IX is motion with the constraint `dewitt(b′) + wallPot b = 0` (`BianchiNine.bianchiNine_gauge_isVacuum_iff`);
2. quantised, `wdwOp Ψ = (c/2) wallPot(−β) Ψ`, it is a wave equation in the time `s` whose space part is `hypLap + pot c s` on the whole
   half-plane (`quantum_polar`);
3. for `s` large the solutions of `(hypLap + pot c s + 1 + η) u = f` solve that equation across the walls (`slice_equation`);
4. as `s → ∞` they converge, and the limit is zero beyond the walls and is the solution for the Laplacian with zero on the walls
   (`dirichlet_walls`);
5. a source that is a Hecke wave on the table gives that Hecke wave (`hecke_limit`).

What is taken, not derived: the ordering of the quantised constraint (the wave operator of the DeWitt metric), and the sector odd under the
relabellings of the axes, which gives the two symmetry walls `β₁ = β₂` and `β₂ = β₃`. The curvature walls `βᵢ = 0` come from the potential.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter UpperHalfPlane
open scoped Topology
open RH.GravityLaw RH.GravityLaw.BianchiNine RH.BilliardBound RH.GravityLaw.WaveBasis
open RH.GravityLaw.DeWittWave (nappe)
open RH.GravityLaw.ManyPoints (lap1)
open RH.Paths.Scattering (hypLap)
open RH.WallLattice (betaVec)
open scoped ENNReal

/-- A Hecke wave, cut off at the walls, is in `L²` of the half-plane. -/
theorem wave_memLp_big {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s₀ lam) :
    MemLp (bigTable.indicator fun z : ℍ => ψ z) 2 (volume : Measure ℍ) := by
  rw [memLp_indicator_iff_restrict isOpen_bigTable.measurableSet]
  refine ⟨h.continuous_upper.aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ z in bigTable, ‖ψ z‖ₑ ^ 2 = 6 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 := by
    rw [← setLIntegral_congr parts, lintegral_iUnion measurableSet_part (fun σ τ h => disjoint_part h), tsum_fintype]
    have h2 : ∀ σ : Equiv.Perm (Fin 3), ∫⁻ z in part σ, ‖ψ z‖ₑ ^ 2 = ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 := fun σ => by
      have hp : MeasurePreserving (fun z : ℍ => relW σ • z) volume volume := measurePreserving_smul (relW σ) volume
      rw [← hp.setLIntegral_comp_preimage_emb (MeasurableEquiv.smul (relW σ)).measurableEmbedding (fun z : ℍ => ‖ψ z‖ₑ ^ 2) tile]
      refine lintegral_congr fun z => ?_
      rw [h.oddW.enorm (relW σ) z]
    rw [Finset.sum_congr rfl fun σ _ => h2 σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.factorial]
  have h3 : eLpNorm (fun z : ℍ => ψ z) 2 (volume.restrict bigTable) ^ 2 < ⊤ := by
    rw [eLpNorm_sq, h1]
    exact ENNReal.mul_lt_top (by norm_num) h.lintegral_tile_ne_top.lt_top
  exact (ENNReal.pow_lt_top_iff.1 h3).resolve_right two_ne_zero

/-- The Hecke wave on the table as a source on the half-plane. -/
def src {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s₀ lam) : L2 := (wave_memLp_big h).toLp _

theorem src_ae {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s₀ lam) :
    src h =ᵐ[volume] bigTable.indicator fun z : ℍ => ψ z := MemLp.coeFn_toLp _

theorem src_rel {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s₀ lam) : RelOdd (src h) :=
  (relOdd_indicator fun g _ z => h.oddW g z).congr (src_ae h)

/-- **Every Hecke wave is the limit of solutions of the quantum equation with the real potential**: with the wave `ψ` on the table as source,
the solutions on the half-plane tend to `ψ / (¼ + (Im s)² + 1 + η)` on the tile. -/
theorem hecke_limit {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {ι : Type} {b : HilbertBasis ι ℂ H} {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
    (hb : IsWaveBasis b ψ s lam) (j : ι) :
    Tendsto (fun t => res (wave (qs c η t) (src (hb j).wave))) atTop (𝓝 ((((1 / 4 + (s j).im ^ 2 + 1 + η : ℝ) : ℂ)⁻¹) • b j)) := by
  set f := src (hb j).wave
  obtain ⟨U, -, h1, -, -, h2⟩ := dirichlet_walls hc hη.le (src_rel (hb j).wave)
  have hf : res f = b j := by
    refine Lp.ext ?_
    filter_upwards [res_ae f, ae_restrict_of_ae (src_ae (hb j).wave), (hb j).rep, ae_restrict_mem measurableSet_tile] with z a a' d hz
    exact a.trans (a'.trans ((indicator_of_mem (tile_subset_bigTable hz) _).trans d.symm))
  -- restriction to the tile is continuous
  have hres : ∀ u v : L2, ‖res u - res v‖ ≤ ‖u - v‖ := fun u v => by
    have e : res u - res v = res (u - v) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (res u) (res v), res_ae u, res_ae v, res_ae (u - v), ae_restrict_of_ae (Lp.coeFn_sub u v)] with z a b d e k
      rw [a, Pi.sub_apply, b, d, e, k, Pi.sub_apply]
    rw [e, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (res_ae (u - v))]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have h3 : Tendsto (fun t => res (wave (qs c η t) f)) atTop (𝓝 (res (U 0))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => hres _ _) h1
  have h4 : res (U 0) = (((1 / 4 + (s j).im ^ 2 + 1 + η : ℝ) : ℂ)⁻¹) • b j := by
    rw [(wave_spectral_theorem hb).2.2.2.2.1.2, mem_graph_diagOp] at h2
    refine b.repr.injective (lp.ext (funext fun k => ?_))
    have h5 : b.repr (res f - ((1 + η : ℝ) : ℂ) • res (U 0)) k = ((1 / 4 + (s k).im ^ 2 : ℝ) : ℂ) * b.repr (res (U 0)) k := h2 k
    rw [hf] at h5
    have e1 : b.repr (b j - ((1 + η : ℝ) : ℂ) • res (U 0)) k = b.repr (b j) k - ((1 + η : ℝ) : ℂ) * b.repr (res (U 0)) k := by
      rw [map_sub, map_smul]; rfl
    have e2 : b.repr ((((1 / 4 + (s j).im ^ 2 + 1 + η : ℝ) : ℂ)⁻¹) • b j) k = ((1 / 4 + (s j).im ^ 2 + 1 + η : ℝ) : ℂ)⁻¹ * b.repr (b j) k := by
      rw [map_smul]; rfl
    rw [e1] at h5
    refine Eq.trans ?_ e2.symm
    classical
    have hk : ((1 / 4 + (s k).im ^ 2 + 1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have h6 : b.repr (b j) k = ((1 / 4 + (s k).im ^ 2 + 1 + η : ℝ) : ℂ) * b.repr (res (U 0)) k := by
      push_cast at h5 ⊢
      linear_combination h5
    by_cases hjk : j = k
    · subst hjk
      rw [h6, inv_mul_cancel_left₀ hk]
    · rw [repr_self_apply, if_neg hjk] at h6 ⊢
      rw [mul_zero]
      exact (mul_eq_zero.1 h6.symm).resolve_left hk
  rwa [h4] at h3

/-- **The walls, derived.** From Einstein's constraint for the homogeneous vacuum universe to the Laplacian with zero on the walls, with the real
exponential potential in between and no condition put in at a wall. -/
theorem quantum_walls {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    -- the classical constraint
    type_of% (@bianchiNine_gauge_isVacuum_iff) ∧
    -- its quantisation is a wave equation with the space part `hypLap + pot c s` on the whole half-plane
    (∀ Ψ : Coord 3 → ℂ, ContDiffOn ℝ 2 Ψ nappe → (IsQuantum (c / 2) Ψ ↔ ∀ (s : ℝ) (z : ℍ), 0 < s →
      deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv (fun w : ℝ => Ψ (betaOf w z)) u) s +
        (hypLap (fun z' => Ψ (betaVec s z'.re z'.im)) z + ((c * s ^ 2 * wallPot (-betaOf s z) : ℝ) : ℂ) * Ψ (betaOf s z)) = 0)) ∧
    ∀ f : L2, RelOdd f →
      -- the solutions with the real potential solve the equation on the whole half-plane
      (∀ᶠ s : ℝ in atTop, ∀ v : ℍ → ℂ, IsTestH v →
        ∫ z, wave (qs c η s) f z * (lap1 v z + ((c * s ^ 2 * wallPot (-betaOf s z) + 1 + η : ℝ) : ℂ) * v z) = ∫ z, f z * v z) ∧
      -- toward the singularity they converge to a wave that is zero beyond the walls and solves the Dirichlet problem on the tile
      ∃ u : L2, Tendsto (fun s => wave (qs c η s) f) atTop (𝓝 u) ∧ (∀ᵐ z, z ∉ bigTable → u z = 0) ∧
        (res u, res f - ((1 + η : ℝ) : ℂ) • res u) ∈ lapOp.closure.graph := by
  refine ⟨@bianchiNine_gauge_isVacuum_iff, fun Ψ hΨ => ?_, fun f hf => ⟨slice_equation hc hη hf, ?_⟩⟩
  · have h := quantum_polar (c := c / 2) hΨ
    rw [show 2 * (c / 2) = c by ring] at h
    exact h
  · obtain ⟨U, -, h1, h2, -, h3⟩ := dirichlet_walls hc hη.le hf
    exact ⟨U 0, h1, h2, h3⟩

end RH.GravityLaw.QuantumWalls
