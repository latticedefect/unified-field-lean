import Vendor.Whole.Dec25.RootIILimit.FlipGap
import Vendor.Whole.Dec25.RootIILimit.SeedFast

/-!
# Root II: the gap is there, so the renormalisation must run

`SeedCollapse.lean` proves that `CoreInputs'` (insertions of slope bounded in the number of points) forces the gap of the
lattice, in lattice units, to close like `1/n` at every time (`gap_closes`). `FlipGap.lean` proves `weakGap : WeakGap T`: at
weak coupling of neighbours the gap is bounded below uniformly in the number of points (from
`RH.GravityLaw.CircleBox.exists_uniform_gap`, `Vendor/Whole/Dec25/CircleBox/SpaceGap.lean`). Put together:

* `core_Z_zero`: `CoreInputs'` with such insertions forces `Z ħ n → 0` as `n → ∞`, at each `ħ`.
* `no_core_one`: `CoreInputs'` fails at `Z = 1`, for every phase and rate.

Both were found and compiled by an independent checker of the `Seed*` modules (2026-12-25, in its check file) and are brought
into the tree here with the proofs unchanged.

What it says: a limit with something in it needs the lattice tuned towards the point where its gap closes, so the coupling
`ħZ` has to change with the number of points. `Renormalised`, which asks the factor to be near `1` uniformly in `n`, forbids
that (`renormalised_no_field'`, `FlipGap.lean`: no field has both `EvolutionClause` and `Clauses` there, for small `ħ`);
`Renormalised'` allows it. With `SpeedGowdy.still_weak` (every limit stands still when `ħ Z (n+1)² → 0`) the window left for
`RootIIRen` with such insertions is: `Z ħ n → 0`, no faster than `1/(n+1)²`. This does **not** refute `RootII'`, because
`Renormalised` does not itself bound the slope of the insertions in `n`.

Used by name: `weakGap` (`FlipGap.lean`), `gap_closes`, `gapN` (`SeedCollapse.lean`, `SeedGap.lean`), `CoreInputs'`
(`Existence.lean`), `gRen_eps`. New: the two compositions.
-/

set_option autoImplicit false
noncomputable section
namespace RH.GravityLaw.RootIILimit
open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root
open scoped Topology InnerProductSpace NNReal Real

variable {κ : Type*} {T : WaveSystem κ} {L : ℝ}

/-- **`CoreInputs'` with insertions of bounded slope forces the renormalisation to `0`**: `Z ħ n → 0` as the number of points
grows, at each `ħ`. Where `Z` stays above a positive number the coupling of neighbours is weak at late times, the gap of the
lattice is then bounded below uniformly (`weakGap`), and `gap_closes` says it must close like `1/n`. -/
theorem core_Z_zero {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
    (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L (gRen Z ħ) (fun _ => A) V ρ θ) :
    Tendsto (fun n => Z ħ n) atTop (𝓝 0) := by
  obtain ⟨e, γ, he, hγ, hg⟩ := weakGap T
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans (hZ n), fun z hz => ?_⟩
  have ht : Tendsto (fun τ : ℝ => Real.exp (-2 * τ) / (ħ * z) ^ 2) atTop (𝓝 (0 / (ħ * z) ^ 2)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).div_const _
  rw [zero_div] at ht
  obtain ⟨τ, hτ⟩ := (ht.eventually_le_const he).exists
  obtain ⟨C, hC⟩ := gap_closes hħ hZ hL hV hA I τ
  obtain ⟨M, hM⟩ := exists_nat_gt (C / γ)
  filter_upwards [eventually_ge_atTop M] with n hn
  by_contra hlt
  push Not at hlt
  have k : γ ≤ gapN T n (eps (gRen Z ħ) n τ) := hg n _ (eps_nonneg _ _ _) (by
    rw [gRen_eps n (mul_pos hħ (hZ n)).le]
    refine le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_) hτ
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlt hħ.le) 2)
  have k2 := (mul_le_mul_of_nonneg_left k (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).trans (hC n)
  have k3 : (M : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hγ] at hM
  nlinarith

/-- **In particular `Z = 1` is excluded**, for all phases `θ` and rates `ρ`. -/
theorem no_core_one {ħ : ℝ} (hħ : 0 < ħ) (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) :
    ¬ CoreInputs' T L (gRen (fun _ _ => 1) ħ) (fun _ => A) V ρ θ := fun I =>
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (core_Z_zero (Z := fun _ _ => 1) hħ (fun _ => one_pos) hL hV hA I))

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.core_Z_zero
#print axioms RH.GravityLaw.RootIILimit.no_core_one
