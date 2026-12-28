import Vendor.Whole.Dec28.BoundedExcess.TheirLattice
import Vendor.Whole.Dec27.DefectClimb.TwoCubes

/-!
# Their cube bound is the two-cube defect: with a small constant, the gap has a fixed size in units of the passage block

Tom, 2026-12-28: "whats the big take away here and wiring to the open parts", then "wire it up cheif".

**What is new here.** `RH.DefectClimb.TwoCubes` put the one-box criterion on cubes: `cubeDefect N β L = 16 log Z(L⁴) − log Z((2L)⁴)`,
and `blocked_gap`: if that is below `u < 1/80` on the cubes of sides `bP` and `2bP`, the transfer operator has the ratio
`e^{−m/b}`, `m = −log(80u)/P`, on every side `L ≥ 2bP`. Its docstring: "Read after an exact blocking it is a good one ... the gap that
comes out has a fixed size in physical units", and "at the bottom, where their coupling is `bar > 650000`, nothing bounds
`16 log A − log B`."
* **`cubeDefect_le_of_cubeBoundAt`**: Alpöge and Sussman's cube bound at `m = 2n` is exactly a bound on that number:
  `cubeDefect N β (nℓ) ≤ 16 K n⁴`. No infinite volume enters (the route through `torusExcess` needed it).
* **`gap_of_cubeBoundAt`**: so `K n⁴ < 1/1280` at one coupling gives the ratio `e^{−m/ℓ}` on every side `L ≥ 2ℓn`, with
  `m = −log(1280 K n⁴)/n`: a mass of `m` per block of `ℓ` sites.
* **`gap_of_passage`**: with one `K` at every large `β` (`PassageCubeBound`), `m` does not depend on `β`: at every large `β` the
  transfer operator has the ratio `e^{−m/ℓ(β)}`, `ℓ(β)` the block at the passage. `uniformGap_of_passage_small`: in particular the
  gap holds at every large `β`. `gap_of_theirs`: the same from their bound on their `cubeZ`.

**Reading, not Lean.** Their passage block `ℓ(β)` is the lattice length at which their running coupling reaches a fixed level `P`, a
fixed physical length. A mass `m` per such block is a mass of fixed size in physical units, as the lattice spacing goes to zero:
the continuum gap, not only a lattice gap at each `β`. The threshold is unchanged, `K n*⁴ < 1/1280`, the same as through
`BoundedExcess` and `SmallExcess`.

**Corrected.** The previous pass guessed that `DefectClimb`'s `totalExcess` is our `torusExcess` summed. It is not: it is the sum over
Migdal–Kadanoff steps of the twisted minus the plain heat of bond moving, the free energy of the flux (`excess_is_flux_energy`), on an
inexact blocking. Their bound does not reach it. The exact-blocking statement of `DefectClimb` is `TwoCubes`, and it is the one joined here.

**Triviality check.** `cubeDefect_le_of_cubeBoundAt` is the hypothesis at `m = 2n`, rewritten; `gap_of_cubeBoundAt` is
`blocked_gap` after it. What the module adds is that the two are the same number, so the cube bound feeds the gap criterion with no
loss, and that at the passage the mass comes out per block and uniform in `β`. Whether `K n*⁴ < 1/1280` holds is the open question;
nothing here decides it.

Used by name: `cubeDefect`, `blocked_gap` (`Vendor/Whole/Dec27/DefectClimb/TwoCubes.lean`); `CubeBoundAt`, `PassageCubeBound`,
`coarseSide`, `coarseSide_spec`, `logZ` (`BoundedExcess.lean`); `TheirCubeBoundAt`, `passageCubeBound_of_theirs` (`TheirLattice.lean`);
`UniformGap`, `HasRatio`, `transfer` (`Vendor/Whole/Dec23/TransferOperator/`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CubeExcess

open StatementsV3 RH.OneBox RH.TransferOperator RH.WeakCoupling RH.DefectClimb

/-- **Their cube bound at `m = 2n` is a bound on the two-cube defect.** -/
theorem cubeDefect_le_of_cubeBoundAt {N : ℕ} {β K : ℝ} {q n₀ n₁ ℓ : ℕ} (h : CubeBoundAt N β K q n₀ n₁ ℓ) {n : ℕ}
    (hq : q ∣ n) (hn₀ : q * n₀ ≤ n) (hn₁ : n₁ ≤ n) (hn : 0 < n) :
    cubeDefect N β (ℓ * n) ≤ 16 * K * (n : ℝ) ^ 4 := by
  have hc := h n (2 * n) hq (dvd_mul_of_dvd_right hq 2) hn₀ (hn₀.trans (by omega)) hn₁ (by omega)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : ((2 * n : ℕ) : ℝ) ^ 4 / (n : ℝ) ^ 4 = 16 := by
    push_cast
    field_simp
    ring
  rw [hr, show 2 * n * ℓ = 2 * (ℓ * n) by ring, show n * ℓ = ℓ * n by ring] at hc
  unfold cubeDefect
  unfold logZ at hc
  have e : K * ((2 * n : ℕ) : ℝ) ^ 4 = 16 * K * (n : ℝ) ^ 4 := by push_cast; ring
  linarith

/-- **A small constant at one coupling gives the gap, with a mass of `m` per block of `ℓ` sites.** -/
theorem gap_of_cubeBoundAt {N : ℕ} {β K : ℝ} (hβ : 0 ≤ β) {q n₀ n₁ ℓ : ℕ} (h : CubeBoundAt N β K q n₀ n₁ ℓ) {n : ℕ}
    (hq : q ∣ n) (hn₀ : q * n₀ ≤ n) (hn₁ : n₁ ≤ n) (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hK : 0 < K)
    (hsmall : K * (n : ℝ) ^ 4 < 1 / 1280) (L : ℕ) [NeZero L] (hL : 2 * (ℓ * n) ≤ L) :
    HasRatio (transfer N L β) (Real.exp (-(-Real.log (80 * (16 * K * (n : ℝ) ^ 4)) / n / ℓ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu0 : 0 < 16 * K * (n : ℝ) ^ 4 := mul_pos (mul_pos (by norm_num) hK) (pow_pos hn0 4)
  have hc := cubeDefect_le_of_cubeBoundAt h hq hn₀ hn₁ (by omega)
  unfold cubeDefect at hc
  exact blocked_gap hβ hℓ hn rfl rfl hu0 (by linarith) hc L hL

/-- **With one small constant at every large `β`, the gap at every large `β` has the same mass per passage block.** -/
theorem gap_of_passage {N : ℕ} {c K : ℝ} {q n₀ n₁ : ℕ} (hq : 0 < q) (h : PassageCubeBound N c K q n₀ n₁) (hK : 0 < K)
    (hsmall : K * (coarseSide q n₀ n₁ : ℝ) ^ 4 < 1 / 1280) :
    ∃ m : ℝ, 0 < m ∧ ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ ℓ : ℕ, 0 < ℓ ∧ ((coarseSide q n₀ n₁ * ℓ : ℕ) : ℝ) ≤ Real.exp (c * β) ∧
      ∀ (L : ℕ) [NeZero L], 2 * (ℓ * coarseSide q n₀ n₁) ≤ L → HasRatio (transfer N L β) (Real.exp (-(m / ℓ))) := by
  obtain ⟨hd, h0, h1, h2⟩ := coarseSide_spec hq n₀ n₁
  set n := coarseSide q n₀ n₁ with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu0 : 0 < 80 * (16 * K * (n : ℝ) ^ 4) := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) hK) (pow_pos hn0 4)
    linarith
  have hu1 : 80 * (16 * K * (n : ℝ) ^ 4) < 1 := by linarith
  refine ⟨-Real.log (80 * (16 * K * (n : ℝ) ^ 4)) / n, div_pos (neg_pos.2 (Real.log_neg hu0 hu1)) hn0, ?_⟩
  obtain ⟨β₀, hb⟩ := h
  refine ⟨max β₀ 0, fun β hβ => ?_⟩
  obtain ⟨ℓ, hℓ, hcube, hside⟩ := hb β ((le_max_left _ _).trans hβ)
  exact ⟨ℓ, hℓ, hside, fun L _ hL =>
    gap_of_cubeBoundAt ((le_max_right _ _).trans hβ) hcube hd h0 h1 h2 hℓ hK hsmall L hL⟩

/-- In particular the lattice gap `UniformGap N β` at every large `β`. -/
theorem uniformGap_of_passage_small {N : ℕ} {c K : ℝ} {q n₀ n₁ : ℕ} (hq : 0 < q) (h : PassageCubeBound N c K q n₀ n₁)
    (hK : 0 < K) (hsmall : K * (coarseSide q n₀ n₁ : ℝ) ^ 4 < 1 / 1280) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → UniformGap N β := by
  obtain ⟨m, hm, β₀, hb⟩ := gap_of_passage hq h hK hsmall
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨ℓ, hℓ, -, hg⟩ := hb β hβ
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  exact ⟨m / ℓ, div_pos hm hℓ', 2 * (ℓ * coarseSide q n₀ n₁), fun L _ hL => hg L hL⟩

/-- **The same from Alpöge and Sussman's bound on their `cubeZ` at `SU(N)`.** -/
theorem gap_of_theirs {N lieDim : ℕ} {casimir c K : ℝ} {q n₀ n₁ : ℕ} (hq : 0 < q) (hn₁ : 0 < n₁)
    (h : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ ℓ : ℕ, 0 < ℓ ∧ Theirs.TheirCubeBoundAt N lieDim casimir β K q n₀ n₁ ℓ ∧
      ((coarseSide q n₀ n₁ * ℓ : ℕ) : ℝ) ≤ Real.exp (c * β))
    (hK : 0 < K) (hsmall : K * (coarseSide q n₀ n₁ : ℝ) ^ 4 < 1 / 1280) :
    ∃ m : ℝ, 0 < m ∧ ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ ℓ : ℕ, 0 < ℓ ∧ ((coarseSide q n₀ n₁ * ℓ : ℕ) : ℝ) ≤ Real.exp (c * β) ∧
      ∀ (L : ℕ) [NeZero L], 2 * (ℓ * coarseSide q n₀ n₁) ≤ L → HasRatio (transfer N L β) (Real.exp (-(m / ℓ))) :=
  gap_of_passage hq (Theirs.passageCubeBound_of_theirs hn₁ h) hK hsmall

end RH.CubeExcess

#print axioms RH.CubeExcess.cubeDefect_le_of_cubeBoundAt
#print axioms RH.CubeExcess.gap_of_cubeBoundAt
#print axioms RH.CubeExcess.gap_of_passage
#print axioms RH.CubeExcess.uniformGap_of_passage_small
#print axioms RH.CubeExcess.gap_of_theirs
