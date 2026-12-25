import Vendor.Whole.Dec24.GravityLaw.KerrChiral
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# WaveDoors, J1a: one band, every shape of a Ramanujan bound, for one real `λ` and one `q > 0`

The tree states Ramanujan's bound in many shapes, each proved for its own family: the odd Hecke waves at `q = p`
(`RH.GravityLaw.WaveRamanujan`, `HoleLattice`, `KerrChiral`, `RH.PrimeLayer.DecayCone`) and the Hurwitz walk at
`q = p^{n+1}` (`RH.HurwitzWalk.Shapes`, `LocalRH`). Every one of them is a statement about one real number `λ` and one
positive number `q`. Here they are proved once for abstract `(λ, q)`, and the wave statements are read off as the instance
`q = p`, `λ = Re λ_p`. The walk's instance is `BandWalk.lean`, the light-cone shapes (local zeros, covers) `BandCone.lean`.

**Used by name.**
* `RH.HeckeHoles.kerrDelta`, `RH.HeckeHoles.hole_two_horizons_iff` (`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean`);
* `RH.GravityLaw.KerrChiral.bulk_time_iff`, `rp_iff_no_bulk_time`, `RH.GravityLaw.KerrInterior.wedge`,
  `RH.KerrComplexTime.D` (`Vendor/Whole/Dec24/GravityLaw/KerrChiral.lean`, `KerrInterior.lean`);
* `RH.GravityLaw.HoleLattice.exists_line_of_band`, `rp_iff_line`, `rp_iff_no_two_horizons`
  (`Vendor/Whole/Dec24/GravityLaw/HoleLattice.lean`); `RH.WalkAngle.tree_on_line` (`Theorems/Thm_RH_WalkAngle_tree_on_line.lean`);
* `RH.BoostRotation.angle_of_ramanujan` (`Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean`);
* `RH.GravityLaw.WaveRamanujan.RamanujanPetersson`, `abs_le_of_sq_le` (`Vendor/Whole/Dec24/GravityLaw/WaveRamanujan/Door.lean`).

**New.**
* `Band λ q : Prop := λ² ≤ 4q`, and for `q > 0`: `band_iff_abs` (`|λ| ≤ 2√q`), `band_iff_angle` (`λ = 2√q cos θ`),
  `band_iff_no_two_horizons` (the hole `M = λ/4`, `a = √q/2` has no two real horizons), `band_iff_no_bulk_time` (its
  wedge of bulk time is empty); for `q > 1`: `band_iff_line` (`λ = q^ρ + q^{1−ρ}`, `ρ = ½ + it`).
* `band_shapes`: the five at once.
* `rp_iff_band`: `RamanujanPetersson` is `Band (Re λ_p) p` for every wave and prime; `rp_iff_angle` (new for the waves: the real
  angle with `Re λ_p = 2√p cos θ` at every prime, both directions); and the tree's `rp_iff_no_two_horizons`, `rp_iff_line`,
  `rp_iff_no_bulk_time` re-derived as instances of the abstract lemmas (`rp_iff_no_two_horizons_of_band`, ...).

Triviality check: `Band` is a genuine inequality (`Band 2 1` holds at the edge, `Band 3 2` fails, `band_example`), and each shape is an
equivalence between different objects (a quadratic's horizons, a set in the plane, a complex power on the line), not a
restatement; the wave instances are exactly as strong as the open input `RamanujanPetersson`, no more, no less.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveDoors

open Real RH.HeckeHoles RH.BilliardBound

/-- **The Ramanujan band** for one real `λ` and one `q`: `λ² ≤ 4q`. -/
def Band (l q : ℝ) : Prop := l ^ 2 ≤ 4 * q

/-- `Band` is not trivial: `Band 2 1` holds (at the edge) and `Band 3 2` fails. -/
theorem band_example : Band 2 1 ∧ ¬ Band 3 2 := by
  unfold Band; constructor <;> norm_num

/-- **The absolute shape**: `λ² ≤ 4q ↔ |λ| ≤ 2√q`. -/
theorem band_iff_abs {l q : ℝ} (hq : 0 ≤ q) : Band l q ↔ |l| ≤ 2 * √q := by
  unfold Band
  have h2 : (0 : ℝ) ≤ 2 * √q := by positivity
  rw [← sq_le_sq₀ (abs_nonneg l) h2, sq_abs, mul_pow, Real.sq_sqrt hq]
  norm_num

/-- **The real angle**: `λ² ≤ 4q ↔ λ = 2√q cos θ` for a real `θ` (`RH.BoostRotation.angle_of_ramanujan` one way). -/
theorem band_iff_angle {l q : ℝ} (hq : 0 < q) : Band l q ↔ ∃ θ : ℝ, l = 2 * √q * Real.cos θ := by
  rw [band_iff_abs hq.le]
  constructor
  · exact RH.BoostRotation.angle_of_ramanujan hq
  · rintro ⟨θ, rfl⟩
    have hs : 0 ≤ 2 * √q := by positivity
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_of_le_one_right hs (Real.abs_cos_le_one θ)

/-- **No two horizons**: `λ² ≤ 4q` iff the hole `M = λ/4`, `a = √q/2` has no two distinct real horizons
(`RH.HeckeHoles.hole_two_horizons_iff`). -/
theorem band_iff_no_two_horizons {l q : ℝ} (hq : 0 ≤ q) :
    Band l q ↔ ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (l / 4) (√q / 2) r₁ = 0 ∧ kerrDelta (l / 4) (√q / 2) r₂ = 0 := by
  rw [hole_two_horizons_iff hq, not_lt]; rfl

/-- **No bulk time**: `λ² ≤ 4q` iff the hole's wedge of bulk time is empty (`RH.GravityLaw.KerrChiral.bulk_time_iff`). -/
theorem band_iff_no_bulk_time {l q : ℝ} (hq : 0 < q) :
    Band l q ↔ RH.GravityLaw.KerrInterior.wedge (RH.KerrComplexTime.D (l / 4) (√q / 2)) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, RH.GravityLaw.KerrChiral.bulk_time_iff hq, not_lt]; rfl

/-- **The critical line of the tree**: for `q > 1`, `λ² ≤ 4q` iff `λ = q^ρ + q^{1−ρ}` at a point `ρ = ½ + it` of the line
(`RH.GravityLaw.HoleLattice.exists_line_of_band` one way, `RH.WalkAngle.tree_on_line` the other). -/
theorem band_iff_line {l q : ℝ} (hq : 1 < q) :
    Band l q ↔ ∃ t : ℝ, (q : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) + (q : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I)) = (l : ℂ) := by
  have hq0 : 0 < q := by linarith
  constructor
  · exact RH.GravityLaw.HoleLattice.exists_line_of_band hq
  · rintro ⟨t, ht⟩
    rw [RH.WalkAngle.tree_on_line q hq0] at ht
    rw [band_iff_angle hq0]
    exact ⟨t * Real.log q, (Complex.ofReal_injective ht).symm⟩

/-- **Five shapes of one band**, at one `(λ, q)` with `q > 1`. -/
theorem band_shapes {l q : ℝ} (hq : 1 < q) :
    (Band l q ↔ |l| ≤ 2 * √q) ∧ (Band l q ↔ ∃ θ : ℝ, l = 2 * √q * Real.cos θ) ∧
    (Band l q ↔ ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (l / 4) (√q / 2) r₁ = 0 ∧ kerrDelta (l / 4) (√q / 2) r₂ = 0) ∧
    (Band l q ↔ RH.GravityLaw.KerrInterior.wedge (RH.KerrComplexTime.D (l / 4) (√q / 2)) = ∅) ∧
    (Band l q ↔ ∃ t : ℝ, (q : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) + (q : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I)) = (l : ℂ)) :=
  ⟨band_iff_abs (by linarith), band_iff_angle (by linarith), band_iff_no_two_horizons (by linarith),
    band_iff_no_bulk_time (by linarith), band_iff_line hq⟩

/-! ## The waves are the instance `q = p`, `λ = Re λ_p` -/

open RH.GravityLaw.WaveRamanujan

/-- `RamanujanPetersson` is the band at every wave and prime. -/
theorem rp_iff_band : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → Band (lam p).re p :=
  Iff.rfl

/-- Any shape of the band, for every wave and prime, is `RamanujanPetersson`. -/
theorem rp_iff_shape (S : ℝ → ℝ → Prop) (hS : ∀ l : ℝ, ∀ p : ℕ, p.Prime → (Band l p ↔ S l p)) :
    RamanujanPetersson ↔
      ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → S (lam p).re p := by
  rw [rp_iff_band]
  exact forall_congr' fun ψ => forall_congr' fun s => forall_congr' fun lam => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun hp => hS _ p hp

theorem prime_pos {p : ℕ} (hp : p.Prime) : (0 : ℝ) < p := by exact_mod_cast hp.pos
theorem prime_one_lt {p : ℕ} (hp : p.Prime) : (1 : ℝ) < p := by exact_mod_cast hp.one_lt

/-- **New for the waves: the real angle at every prime.** `RamanujanPetersson` holds exactly when every wave's eigenvalue is
`Re λ_p = 2√p cos θ_p` with `θ_p` real, at every prime (the tree had one direction, inside `wave_adelic_rp`). -/
theorem rp_iff_angle : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ∃ θ : ℝ, (lam p).re = 2 * √(p : ℝ) * Real.cos θ :=
  rp_iff_shape (fun l q => ∃ θ : ℝ, l = 2 * √q * Real.cos θ) fun _ _ hp => band_iff_angle (prime_pos hp)

/-- The tree's `HoleLattice.rp_iff_no_two_horizons`, as the instance of `band_iff_no_two_horizons`. -/
theorem rp_iff_no_two_horizons_of_band : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ¬∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta ((lam p).re / 4) (√(p : ℝ) / 2) r₁ = 0 ∧
        kerrDelta ((lam p).re / 4) (√(p : ℝ) / 2) r₂ = 0 :=
  rp_iff_shape (fun l q => ¬∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (l / 4) (√q / 2) r₁ = 0 ∧
    kerrDelta (l / 4) (√q / 2) r₂ = 0) fun _ _ hp => band_iff_no_two_horizons (prime_pos hp).le

/-- The tree's `KerrChiral.rp_iff_no_bulk_time`, as the instance of `band_iff_no_bulk_time`. -/
theorem rp_iff_no_bulk_time_of_band : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      RH.GravityLaw.KerrInterior.wedge (RH.KerrComplexTime.D ((lam p).re / 4) (√(p : ℝ) / 2)) = ∅ :=
  rp_iff_shape (fun l q => RH.GravityLaw.KerrInterior.wedge (RH.KerrComplexTime.D (l / 4) (√q / 2)) = ∅)
    fun _ _ hp => band_iff_no_bulk_time (prime_pos hp)

/-- The tree's `HoleLattice.rp_iff_line` in its real-part form, as the instance of `band_iff_line`. -/
theorem rp_iff_line_of_band : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → ∃ t : ℝ,
      ((p : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) + ((p : ℝ) : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I)) =
        (((lam p).re : ℝ) : ℂ) :=
  rp_iff_shape (fun l q => ∃ t : ℝ, (q : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) +
    (q : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I)) = (l : ℂ)) fun _ _ hp => band_iff_line (prime_one_lt hp)

/-- The instance agrees with the tree's own statements: the band forms and the tree's forms are one statement. -/
theorem tree_forms_agree :
    (RamanujanPetersson ↔ ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ¬∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta ((lam p).re / 4) (√(p : ℝ) / 2) r₁ = 0 ∧
        kerrDelta ((lam p).re / 4) (√(p : ℝ) / 2) r₂ = 0) ∧
    (RamanujanPetersson ↔ ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      RH.GravityLaw.KerrInterior.wedge (RH.KerrComplexTime.D ((lam p).re / 4) (√(p : ℝ) / 2)) = ∅) :=
  ⟨RH.GravityLaw.HoleLattice.rp_iff_no_two_horizons, RH.GravityLaw.KerrChiral.rp_iff_no_bulk_time⟩

end RH.WaveDoors

#print axioms RH.WaveDoors.band_example
#print axioms RH.WaveDoors.band_shapes
#print axioms RH.WaveDoors.rp_iff_angle
#print axioms RH.WaveDoors.rp_iff_no_two_horizons_of_band
#print axioms RH.WaveDoors.rp_iff_no_bulk_time_of_band
#print axioms RH.WaveDoors.rp_iff_line_of_band
#print axioms RH.WaveDoors.tree_forms_agree
