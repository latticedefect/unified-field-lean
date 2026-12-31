import Vendor.Whole.Dec24.FluxSpectrum.CubeSphere
import Vendor.Whole.Dec24.OneLinkSphere.FluxSectors
import Vendor.Whole.Dec25.ThresholdJoins.IntegralityAcross
import Vendor.Whole.Dec29.LehmerMahler.Family
import Vendor.Whole.Dec27.HalfBalance.HalfBalance
import Vendor.Whole.Dec24.AlpogePortErh.PortErh
import Vendor.Whole.Dec28.CarriedColour.TwoCycles
import Vendor.Whole.Dec29.FractalFabric.ClogStep
import Vendor.Whole.Dec30.SwapGrowth.SwapGrowth
import Vendor.Whole.Dec30.SwapGrowth.BlockStep
import Vendor.Whole.Dec30.SwapGrowth.Jitter
import Vendor.Whole.Dec30.TreeStitch.TwistJoins

/-!
# Gauge links: five folders that no other theorem used, each joined to another body of work

Tom, 2026-12-30: "what are the 6 sorries or things not connected", "can't we close and linnk thises".

`FluxSpectrum`, `ThresholdJoins`, `HalfBalance`, `CarriedColour` and `SwapGrowth` were imported by `Vendor.lean` only: no
theorem elsewhere used one of their theorems. Each join below uses one of them to say something neither side had.

1. **One cube is a sphere, flux sector by flux sector** (`FluxSpectrum`, `OneLinkSphere`, `OneBox`). `cube_flux_sectors`: the
   six Wilson weights of a cube of the 4D lattice (`RH.FluxSpectrum.cube_sphere`, the cube's boundary is the six-plaquette
   sphere) split into the two flux sectors of the one-link operator of the sphere (`RH.OneLinkSphere.sphere_sec_eq`). Each
   sector is a sum of sixth powers of eigenvalues `≥ 0` (`sphere_sectors_spectral`), so it is `≥ 0` and at most the square of
   the same sector of the three-plaquette sphere (`RH.OneBox.Spectral.sq_le`). `cube_twist_le`: a unit of 't Hooft flux
   through a cube never adds weight.
2. **Klein's `(2, 3, 7)`: the least area and the least Mahler measure on one diagram** (`ThresholdJoins`, `LehmerMahler`,
   `PlaneJoins`). `klein_star_minima`: over the hyperbolic `(2, 3, r)` the orbifold area is at least `π/21`
   (`RH.ThresholdJoins.groupArea_ge_klein`) and the polynomial `E_{r+3}` has Mahler measure at least Lehmer's `λ`
   (`RH.LehmerMahler.En_lehmer`, which needs `r ≥ 7`, exactly hyperbolicity). At `r = 7` both are reached on one object, the
   star `T_{2,3,7}`: its form has the weight `−area/2π` at the centre (`RH.PlaneJoins.starForm_groupArea`), its Gram matrix is
   `starG` (`e10Form_gram`), and the product of the reflections in its ten walls has characteristic polynomial `E₁₀`
   (`coxStar_charpoly`, `En_four`), of Mahler measure `λ`. **What is not proved:** for `r ≠ 7` the tree does not prove that
   `E_{r+3}` is the Coxeter polynomial of the `(2, 3, r)` star; for those `r` the two bounds sit on one index, not on one
   proved object.
3. **RH is the balance of BSD's leg at `∞`** (`HalfBalance`, Alpöge's ERH). `rh_iff_balanced`: Mathlib's `RiemannHypothesis`
   holds exactly when every nontrivial zero `ρ` of `ζ` balances BSD's leg of index `2` with the Dirichlet scale `|2^{−ρ}|²`
   at `∞` (`RH.HalfBalance.quot_balanced_iff`). `zero_balances`: with RH proved (`RH.AlpogePortErh.riemann_hypothesis`),
   every nontrivial zero balances the leg of every index `N > 1`, puts the Euler radius on the sphere `√N/2` of the vacuum
   hole of `N`, strictly between its two horizons, is fixed by the mirror `s ↦ 1 − s`, and has `|N^{−ρ}|` equal to OpenAI's
   weight (`RH.HalfBalance.one_half`).
4. **The clog's three-element lemma is the square of the carried-colour floor** (`CarriedColour`, `FractalFabric`).
   `third_sqrt`: `√(span A B · len C) ≤ √(span A C) + √(span B C)` for every `A, B, C ∈ SU(2)`, from
   `RH.CarriedColour.deficit_floor` (two cycles share an axis only as far as their holonomies commute) at the axis of `C`.
   `third_of_floor`: so `RH.Clog.third`, the lemma behind `RH.Clog.unit_two` (two crossed units cost at least `2`), follows,
   and `third_sqrt` is sharper whenever `span A C ≠ span B C`. (`RH.CarriedColour.cost_floor` is `RH.Clog.third` with
   `len C = 1`, the same inequality.)
5. **Swaps and clogs fall at one rate** (`SwapGrowth`, `FractalFabric`, `TwistJoins`). `swaps_cube_rate`: on the cube `L⁴`
   the number of swaps of the twisted torus, `RH.SwapGrowth.swaps L β L L`, falls like `e^{−leastClog(L) β}`:
   `−log(swaps)/β → leastClog L`, the least price of two crossed units (`RH.ClogLimit.leastClog`), the same rate as the
   fabric's clog count (`RH.ClogStep.count_rate`). Through `RH.SwapGrowth.swaps_eq_artanh` and
   `RH.TreeStitch.TwistJoins.Z0_eq_twistedZ`, `Z1_eq_twistedZ` the swap number is `artanh` of the crossed twist over the single
   twist of Seth's torus. The two numbers are not equal: the clog count divides by the untwisted torus, the swap number by the
   single twist; only their rates are.
   `cube_sectors_fall`: the twisted torus's two cubic partition functions fall when the side doubles
   (`RH.SwapGrowth.sector_le`).
6. **The jitter's gain is the cell's exponent (an identification of constants, thin)** (`SwapGrowth`, `CellDefect`,
   `FractalFabric`). `jitter_is_cell`: the gain `2^{11/3}` that the jitter of a swap gives at one doubling
   (`RH.SwapGrowth.jitter_gain`) is `2` to the integral of the cell's density (`RH.CellDefect.glue_parts`), and it is the
   doubling of `RH.Clog.doubling`, `2⁴ / 2^{∫ 2x(1−x)}`, where `RH.Clog.doubling` has the fall of the coupling typed in and the
   jitter computes it (`RH.SwapGrowth.gain_is_running`). The cell's screening `∫₀¹ 2x(1−x) = 1/3` is `−4 ζ(−1)`, twice the
   jitter's screening `1/6 = −2 ζ(−1)` (`RH.SwapGrowth.screening_zeta`). The two files read `2⁴` alike once the range is
   counted: in the jitter it is the two levels at zero over the fourfold range of proper time a doubling adds,
   `2 · log 4 = 4 log 2`; in the cell it is `∫₀¹ 4`. Both sides are numbers already derived in their files; what is new is only
   that they are one number.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TreeStitch.LinksGauge

/-! ## 1. One cube is a sphere, flux sector by flux sector -/

section cube

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.YangMillsTheta
open YMIRBasin.ConcreteHaar (negOne)

/-- The six Wilson weights of the cube at `x` in the directions `μ, ν, ρ`, the first face twisted by `(−1)^tw`, integrated
over all links: the left side of `RH.FluxSpectrum.cube_sphere`. -/
def cubeZ {L : ℕ} [NeZero L] (x : LatticeSite L) (μ ν ρ : Fin 4) (β : ℝ) (tw : ZMod 2) : ℝ :=
  ∫ U, plaqWeight β (negOne ^ tw.val * plaquetteHolonomy U (latticeShift x ρ) μ ν) *
      (plaqWeight β (plaquetteHolonomy U x μ ρ) * (plaqWeight β (plaquetteHolonomy U (latticeShift x μ) ν ρ) *
      (plaqWeight β (plaquetteHolonomy U (latticeShift x ν) μ ρ) * (plaqWeight β (plaquetteHolonomy U x ν ρ) *
      plaqWeight β (plaquetteHolonomy U x μ ν))))) ∂latticeHaar 2 L

/-- The cube is the sphere of six plaquettes with the same twist (`RH.FluxSpectrum.cube_sphere`). -/
theorem cubeZ_eq_sphere {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ ν ρ : Fin 4} (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ)
    (x : LatticeSite L) {β : ℝ} (hβ : 0 < β) (tw : ZMod 2) : cubeZ x μ ν ρ β tw = genusZ β 0 5 tw :=
  RH.FluxSpectrum.cube_sphere hL hμν hμ hν x hβ tw

/-- **The flux sectors of one cube.** For `L ≥ 2`, distinct directions and `β > 0`, and `s = ±1`: the sector
`(cube + s · twisted cube)/2` is the flux sector `s` of the one-link operator of the sphere after six steps; it is `≥ 0`; and it is
at most the square of the same sector of the sphere of three plaquettes. -/
theorem cube_flux_sectors {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ ν ρ : Fin 4} (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ)
    (x : LatticeSite L) {β : ℝ} (hβ : 0 < β) {s : ℝ} (hs : s * s = 1) :
    (cubeZ x μ ν ρ β 0 + s * cubeZ x μ ν ρ β 1) / 2 = (RH.OneLinkSphere.linkTwist β).sec s 6 ∧
    0 ≤ (cubeZ x μ ν ρ β 0 + s * cubeZ x μ ν ρ β 1) / 2 ∧
    (cubeZ x μ ν ρ β 0 + s * cubeZ x μ ν ρ β 1) / 2 ≤ ((genusZ β 0 2 0 + s * genusZ β 0 2 1) / 2) ^ 2 := by
  have hS := RH.OneLinkSphere.sphere_sectors_spectral hβ.le hs
  have h6 : (RH.OneLinkSphere.linkTwist β).sec s 6 = (genusZ β 0 5 0 + s * genusZ β 0 5 1) / 2 :=
    RH.OneLinkSphere.sphere_sec_eq β 5 hs
  have h3 : (RH.OneLinkSphere.linkTwist β).sec s 3 = (genusZ β 0 2 0 + s * genusZ β 0 2 1) / 2 :=
    RH.OneLinkSphere.sphere_sec_eq β 2 hs
  rw [cubeZ_eq_sphere hL hμν hμ hν x hβ 0, cubeZ_eq_sphere hL hμν hμ hν x hβ 1, ← h6, ← h3]
  exact ⟨rfl, hS.nonneg (by norm_num), hS.sq_le (n := 3) (by norm_num)⟩

/-- **A unit of 't Hooft flux through a cube never adds weight**: `|twisted cube| ≤ cube`. -/
theorem cube_twist_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ ν ρ : Fin 4} (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ)
    (x : LatticeSite L) {β : ℝ} (hβ : 0 < β) : |cubeZ x μ ν ρ β 1| ≤ cubeZ x μ ν ρ β 0 := by
  have h1 := (cube_flux_sectors hL hμν hμ hν x hβ (s := 1) (by norm_num)).2.1
  have h2 := (cube_flux_sectors hL hμν hμ hν x hβ (s := -1) (by norm_num)).2.1
  rw [abs_le]
  constructor <;> linarith

end cube

/-! ## 2. Klein's `(2, 3, 7)`: the least area and the least Mahler measure on one diagram -/

section klein

open RH.TriangleFamily Real Matrix

attribute [local instance 10000] instDecidableEqFin

/-- A hyperbolic `(2, 3, r)` has `r ≥ 7`. -/
theorem seven_le_of_hyperbolic {r : ℕ} (h : (⟨2, 3, (r : ℕ∞)⟩ : TriType).IsHyperbolic) : 7 ≤ r := by
  obtain ⟨-, -, hr, hs⟩ := h
  have hs' : invOrd 2 + invOrd 3 + invOrd (r : ℕ∞) < 1 := hs
  rw [invOrd_ofNat_vendored 2, invOrd_ofNat_vendored 3, invOrd_coe_vendored] at hs'
  have hr2 : ((2 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := hr
  have hr' : 2 ≤ r := by exact_mod_cast hr2
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  by_contra hlt
  have h6 : (r : ℝ) ≤ 6 := by exact_mod_cast (show r ≤ 6 by omega)
  have h7 : 1 / (6 : ℝ) ≤ 1 / (r : ℝ) := one_div_le_one_div_of_le hrpos h6
  push_cast at hs'
  linarith

/-- **Klein's `(2, 3, 7)` holds both minima, on one diagram.** Over every hyperbolic `(2, 3, r)`: the orbifold area is at least
`π/21`, and the polynomial `E_{r+3}` has Mahler measure at least Lehmer's `λ`. At `r = 7` both are reached on the star
`T_{2,3,7}`: its form leaves the weight `−area/2π` on the centre, its Gram matrix is `starG`, the area is `π/21`, and the product of
the reflections in the ten walls of `starG` (`RH.PlaneJoins.coxStar`) has characteristic polynomial `E₁₀`, of Mahler measure `λ`.

For `r ≠ 7` the tree does not prove that `E_{r+3}` is the Coxeter polynomial of the `(2, 3, r)` star: there the two bounds share
the index `r` and the hyperbolicity, not a proved diagram. -/
theorem klein_star_minima :
    (∀ r : ℕ, (⟨2, 3, (r : ℕ∞)⟩ : TriType).IsHyperbolic →
      π / 21 ≤ groupArea 2 3 (r : ℕ∞) ∧ RH.LehmerMahler.lehmerNumber ≤ RH.LehmerMahler.M (RH.LehmerMahler.En (r - 3))) ∧
    (∀ (a b d : ℕ → ℝ) (c : ℝ), YangMills.TriangleLattice.starForm 2 3 7 a b d c =
      YangMills.TriangleLattice.starSquares 2 3 7 a b d c - groupArea 2 3 7 / (2 * π) * c ^ 2) ∧
    (∀ v : Fin 10 → ℝ, YangMills.TriangleLattice.e10Form v = v ⬝ᵥ (RH.PlaneJoins.starG.map (Int.cast : ℤ → ℝ) *ᵥ v)) ∧
    groupArea 2 3 7 = π / 21 ∧
    RH.PlaneJoins.coxStar.charpoly = RH.LehmerMahler.En 4 ∧
    RH.LehmerMahler.M RH.PlaneJoins.coxStar.charpoly = RH.LehmerMahler.lehmerNumber := by
  refine ⟨fun r h => ⟨RH.ThresholdJoins.groupArea_ge_klein (T := ⟨2, 3, (r : ℕ∞)⟩) h,
      RH.LehmerMahler.En_lehmer (r - 3) (by have := seven_le_of_hyperbolic h; omega)⟩,
    fun a b d c => RH.PlaneJoins.starForm_groupArea (by norm_num) (by norm_num) (by norm_num) a b d c,
    RH.PlaneJoins.e10Form_gram, RH.ThresholdJoins.groupArea_gap_sharp.2, ?_, ?_⟩
  · rw [RH.PlaneJoins.coxStar_charpoly, RH.LehmerMahler.En_four]
  · rw [RH.PlaneJoins.coxStar_charpoly, ← RH.LehmerMahler.En_four, RH.LehmerMahler.En_four_mahler]

end klein

/-! ## 3. RH is the balance of BSD's leg at `∞` -/

section half

attribute [local instance 10000] instDecidableEqFin

/-- **RH is the balance of BSD's leg of index `2` at every zero.** Mathlib's `RiemannHypothesis` holds exactly when every
nontrivial zero `s` of `ζ` balances the leg of index `2` with the form at `∞` scaled by `|2^{−s}|²`. -/
theorem rh_iff_balanced : RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    (RH.BsdRank.quotInf (Nat.zero_lt_of_lt (by norm_num : 1 < 2)) (RH.HalfBalance.weight 2 s)
      (RH.HalfBalance.weight_pos (Nat.zero_lt_of_lt (by norm_num : 1 < 2)) s)).BalancedInf := by
  constructor
  · intro h s hz ht h1
    exact (RH.HalfBalance.quot_balanced_iff (N := 2) (by norm_num) s).2 (h s hz ht h1)
  · intro h s hz ht h1
    exact (RH.HalfBalance.quot_balanced_iff (N := 2) (by norm_num) s).1 (h s hz ht h1)

/-- **Every zero balances every leg.** With RH proved: at every nontrivial zero `ρ` of `ζ` and every `N > 1`, the leg of index
`N` scaled by `|N^{−ρ}|²` is balanced at `∞`; the Euler radius `1/(2|N^{−ρ}|)` is the radius `√N/2` of the vacuum hole of `N`,
strictly between its two horizons, and the mirror `s ↦ 1 − s` fixes it; and `|N^{−ρ}| = ∏_{p ∣ N} p^{−v_p(N)/2}`, the weight of
OpenAI's rank proof. -/
theorem zero_balances {ρ : ℂ} (hz : riemannZeta ρ = 0) (ht : ¬∃ n : ℕ, ρ = -2 * (n + 1)) (h1 : ρ ≠ 1) {N : ℕ}
    (hN : 1 < N) :
    (RH.BsdRank.quotInf (Nat.zero_lt_of_lt hN) (RH.HalfBalance.weight N ρ)
      (RH.HalfBalance.weight_pos (Nat.zero_lt_of_lt hN) ρ)).BalancedInf ∧
    RH.HalfBalance.radius N ρ = √(N : ℝ) / 2 ∧
    RH.HalfBalance.radius N (1 - ρ) = RH.HalfBalance.radius N ρ ∧
    (RH.KerrComplexTime.rm (((N : ℝ) + 1) / 4) (√(N : ℝ) / 2) < RH.HalfBalance.radius N ρ ∧
      RH.HalfBalance.radius N ρ < RH.KerrComplexTime.rp (((N : ℝ) + 1) / 4) (√(N : ℝ) / 2)) ∧
    ‖(N : ℂ) ^ (-ρ)‖ = ∏ p ∈ N.primeFactors, (p : ℝ) ^ (-(N.factorization p : ℝ) / 2) := by
  have hre : ρ.re = 1 / 2 := RH.AlpogePortErh.riemann_hypothesis ρ hz ht h1
  obtain ⟨b1, b2, -, b4, ⟨b5, b6⟩, -, b7⟩ := RH.HalfBalance.one_half hN ρ
  have hr := b2.2 hre
  refine ⟨b1.2 hre, hr, b4.2 hre, ⟨?_, ?_⟩, b7 hre⟩
  · rw [hr]; exact b5
  · rw [hr]; exact b6

end half

/-! ## 4. The clog's three-element lemma is the square of the carried-colour floor -/

section colour

open StatementsV3 YMIRBasin.ConcreteHaar RH.SharedLink RH.AxisField RH.FixedBox

theorem span_nonneg (X Y : SUN 2) : 0 ≤ RH.Clog.span X Y := by unfold RH.Clog.span; positivity

theorem span_eq (X Y : SUN 2) : RH.Clog.span X Y = vv X * vv Y - vw X Y ^ 2 := by
  unfold RH.Clog.span vv vw; ring

/-- The size of a commutator is twice the root of the area its axes span. -/
theorem sz_comm (X Y : SUN 2) : sz (X * Y * X⁻¹ * Y⁻¹) = 2 * √(RH.Clog.span X Y) := by
  have h := comm_sq X Y
  rw [← span_eq] at h
  rw [← Real.sqrt_sq (sz_nonneg _), h, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- At the axis `q` of `C`: `span q X · len C = span X C`. -/
theorem span_axis (X C : SUN 2) (h : 0 < vv C) : RH.Clog.span (axisOf C h) X * vv C = RH.Clog.span X C := by
  obtain ⟨hq, hv⟩ := axisOf_vw C X h
  rw [span_eq, span_eq, vv_of_axis hq]
  have e : vw X C = vw C X := by unfold vw; ring
  rw [e]
  linear_combination (-1 : ℝ) * hv

/-- **The square root of the clog's three-element lemma.** For every `A, B, C ∈ SU(2)`,
`√(span A B · len C) ≤ √(span A C) + √(span B C)`: `RH.CarriedColour.deficit_floor` at the axis of `C`. -/
theorem third_sqrt (A B C : SUN 2) :
    √(RH.Clog.span A B * RH.Clog.len C) ≤ √(RH.Clog.span A C) + √(RH.Clog.span B C) := by
  have hlen : RH.Clog.len C = vv C := rfl
  rcases (vv_nonneg C).eq_or_lt with h0 | hpos
  · rw [hlen, ← h0, mul_zero, Real.sqrt_zero]
    positivity
  · have hq := (axisOf_vw C A hpos).1
    have hf := RH.CarriedColour.deficit_floor A B (axisOf C hpos) hq
    rw [sz_comm, sz_comm, sz_comm] at hf
    have hA : √(RH.Clog.span (axisOf C hpos) A) * √(vv C) = √(RH.Clog.span A C) := by
      rw [← Real.sqrt_mul (span_nonneg _ _), span_axis A C hpos]
    have hB : √(RH.Clog.span (axisOf C hpos) B) * √(vv C) = √(RH.Clog.span B C) := by
      rw [← Real.sqrt_mul (span_nonneg _ _), span_axis B C hpos]
    rw [hlen, Real.sqrt_mul (span_nonneg _ _), ← hA, ← hB]
    have hs : 0 ≤ √(vv C) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hf hs]

/-- **`RH.Clog.third` from the carried-colour floor**: `span A B · len C ≤ 2 (span A C + span B C)`. -/
theorem third_of_floor (A B C : SUN 2) :
    RH.Clog.span A B * RH.Clog.len C ≤ 2 * (RH.Clog.span A C + RH.Clog.span B C) := by
  have h := third_sqrt A B C
  have h0 : 0 ≤ RH.Clog.span A B * RH.Clog.len C :=
    mul_nonneg (span_nonneg _ _) (by unfold RH.Clog.len; positivity)
  have ha := Real.sq_sqrt (span_nonneg A C)
  have hb := Real.sq_sqrt (span_nonneg B C)
  have hl := Real.sq_sqrt h0
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  nlinarith [sq_nonneg (√(RH.Clog.span A C) - √(RH.Clog.span B C))]

end colour

/-! ## 5. Swaps and clogs fall at one rate -/

section swaps

open Real StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP RH.TwinObjects RH.Clog RH.ClogLimit Filter Topology

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-- Two exponential bounds with every `ε` give the rate. -/
theorem rate_of_bounds {f : ℝ → ℝ} {e : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ m C β₀ : ℝ, 0 < m ∧ 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      m * exp (-((e + ε) * β)) ≤ f β ∧ f β ≤ C * exp (-((e - ε) * β))) :
    Tendsto (fun β : ℝ => -log (f β) / β) atTop (𝓝 e) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, C, β₀, hm, hC, hb⟩ := h (δ / 2) (half_pos hδ)
  refine ⟨max (max β₀ 1) (4 * (|log C| + |log m| + 1) / δ), fun β hβ => ?_⟩
  have b1 : 1 ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have bβ₀ : β₀ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have b0 : 0 < β := by linarith
  have b2 : |log C| + |log m| + 1 ≤ β * δ / 4 := by
    have := (le_max_right _ _).trans hβ
    rw [div_le_iff₀ hδ] at this
    linarith
  obtain ⟨h1, h2⟩ := hb β bβ₀
  have f0 : 0 < f β := lt_of_lt_of_le (by positivity) h1
  have u1 := log_le_log f0 h2
  have u2 := log_le_log (by positivity) h1
  rw [log_mul hC.ne' (exp_pos _).ne', log_exp] at u1
  rw [log_mul hm.ne' (exp_pos _).ne', log_exp] at u2
  have c1 := le_abs_self (log C)
  have c2 := neg_abs_le (log m)
  have c3 := abs_nonneg (log C)
  have c4 := abs_nonneg (log m)
  rw [Real.dist_eq, show -log (f β) / β - e = (-log (f β) - e * β) / β by field_simp, abs_div, abs_of_pos b0,
    div_lt_iff₀ b0, abs_lt]
  constructor <;> nlinarith

/-- `x/2 ≤ artanh x ≤ 2x` on `(0, 1/2]`. -/
theorem artanh_bounds {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) : x / 2 ≤ artanh x ∧ artanh x ≤ 2 * x := by
  have hx : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [artanh_eq_half_log hx]
  have hm : 0 < 1 - x := by linarith
  have hp : 0 < 1 + x := by linarith
  have hy : 0 < (1 + x) / (1 - x) := div_pos hp hm
  have u := log_le_sub_one_of_pos hy
  have l := one_sub_inv_le_log_of_pos hy
  have e1 : (1 + x) / (1 - x) - 1 = 2 * x / (1 - x) := by field_simp; ring
  have e2 : 1 - ((1 + x) / (1 - x))⁻¹ = 2 * x / (1 + x) := by rw [inv_div]; field_simp; ring
  rw [e1] at u
  rw [e2] at l
  have a1 : 2 * x / (1 - x) ≤ 4 * x := by rw [div_le_iff₀ hm]; nlinarith
  have a2 : x ≤ 2 * x / (1 + x) := by rw [le_div_iff₀ hp]; nlinarith
  constructor <;> linarith

/-- The single twist of the plane `(23)` is soft. -/
theorem soft_single : YMCentre.Twist.q (Pi.single 5 1 : Tw) = 0 := by decide

/-- **Swaps fall at the clog's rate.** On the cube `L⁴` the number of swaps of the twisted torus falls like `e^{−e β}`, `e`
the least price of two crossed units: `−log(swaps L β L L)/β → leastClog L` as `β → ∞`, the rate of the fabric's clog count
(`RH.ClogStep.count_rate`). -/
theorem swaps_cube_rate (L : ℕ) [NeZero L] :
    Tendsto (fun β : ℝ => -log (RH.SwapGrowth.swaps L β L L) / β) atTop (𝓝 (leastClog L)) := by
  refine rate_of_bounds (f := fun β : ℝ => RH.SwapGrowth.swaps L β L L) fun ε hε => ?_
  have hε'0 : 0 < min ε 1 := lt_min hε one_pos
  have hε'1 : min ε 1 ≤ 1 := min_le_right _ _
  have hε'ε : min ε 1 ≤ ε := min_le_left _ _
  have he2 : 2 ≤ leastClog L := le_leastClog fun U => clog_floor U
  obtain ⟨m₀, hm₀, h₀⟩ := le_twistedZ_soft L soft_single hε'0
  obtain ⟨_, ⟨U, rfl⟩, hU⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty fun U : LatticeConfig 2 L => twistedAction crossed U)
    (show sInf (Set.range fun U : LatticeConfig 2 L => twistedAction crossed U) < leastClog L + min ε 1 from
      lt_add_of_pos_right _ hε'0)
  obtain ⟨m₁, hm₁, h₁⟩ := RH.Clog.weight_ge hU
  refine ⟨m₁ / 2, 2 / m₀, max 0 (log (2 / m₀)), by positivity, by positivity, fun β hβ => ?_⟩
  have β0 : 0 ≤ β := (le_max_left _ _).trans hβ
  have βl : log (2 / m₀) ≤ β := (le_max_right _ _).trans hβ
  have e0 : RH.TwistedTorus.Z0 L β L L = twistedZ L β (Pi.single 5 1 : Tw) := RH.TreeStitch.TwistJoins.Z0_eq_twistedZ L β
  have e1 : RH.TwistedTorus.Z1 L β L L = twistedZ L β crossed := RH.TreeStitch.TwistJoins.Z1_eq_twistedZ L β
  have z0 : 0 < twistedZ L β (Pi.single 5 1 : Tw) := twistedZ_pos L β _
  have z1 : 0 < twistedZ L β crossed := twistedZ_pos L β _
  have z0le : twistedZ L β (Pi.single 5 1 : Tw) ≤ 1 := twistedZ_le_one L β0 _
  have z0ge : m₀ * exp (-(min ε 1 * β)) ≤ twistedZ L β (Pi.single 5 1 : Tw) := h₀ β β0
  have z1le : twistedZ L β crossed ≤ exp (-(leastClog L * β)) := twistedZ_le L (fun U => leastClog_le U) β0
  have z1ge : m₁ * exp (-((leastClog L + min ε 1) * β)) ≤ twistedZ L β crossed := h₁ β β0
  set A := twistedZ L β (Pi.single 5 1 : Tw) with hA
  set B := twistedZ L β crossed with hB
  have hx0 : 0 < B / A := div_pos z1 z0
  have hxup : B / A ≤ m₀⁻¹ * exp (-((leastClog L - min ε 1) * β)) := by
    rw [div_le_iff₀ z0]
    calc B ≤ exp (-(leastClog L * β)) := z1le
      _ = m₀⁻¹ * exp (-((leastClog L - min ε 1) * β)) * (m₀ * exp (-(min ε 1 * β))) := by
          rw [show -(leastClog L * β) = -((leastClog L - min ε 1) * β) + -(min ε 1 * β) by ring, exp_add]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left z0ge (by positivity)
  have hxlo : B ≤ B / A := le_div_self z1.le z0 z0le
  have hexp : exp (-((leastClog L - min ε 1) * β)) ≤ m₀ / 2 := by
    have k1 : -((leastClog L - min ε 1) * β) ≤ -β := by nlinarith
    have k2 : exp (-β) ≤ exp (-log (2 / m₀)) := exp_le_exp.2 (by linarith)
    rw [exp_neg (log _), exp_log (by positivity), inv_div] at k2
    exact (exp_le_exp.2 k1).trans k2
  have hx12 : B / A ≤ 1 / 2 := by
    calc B / A ≤ m₀⁻¹ * exp (-((leastClog L - min ε 1) * β)) := hxup
      _ ≤ m₀⁻¹ * (m₀ / 2) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / 2 := by field_simp
  have hBA : B < A := by
    have := (div_le_iff₀ z0).1 hx12
    linarith
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hp : 0 < RH.TwistedTorus.Zs L β 1 L L := by
    rw [RH.TwistedTorus.Zs_eq (l := L) β (s := 1) (by norm_num) hL1 L, e0, e1]
    linarith
  have hm : 0 < RH.TwistedTorus.Zs L β (-1) L L := by
    rw [RH.TwistedTorus.Zs_eq (l := L) β (s := -1) (by norm_num) hL1 L, e0, e1]
    linarith
  rw [RH.SwapGrowth.swaps_eq_artanh hL1 hp hm, e0, e1]
  obtain ⟨a1, a2⟩ := artanh_bounds hx0 hx12
  have g1 : exp (-((leastClog L + ε) * β)) ≤ exp (-((leastClog L + min ε 1) * β)) := exp_le_exp.2 (by nlinarith)
  have g2 : exp (-((leastClog L - min ε 1) * β)) ≤ exp (-((leastClog L - ε) * β)) := exp_le_exp.2 (by nlinarith)
  constructor
  · calc m₁ / 2 * exp (-((leastClog L + ε) * β)) ≤ m₁ / 2 * exp (-((leastClog L + min ε 1) * β)) :=
          mul_le_mul_of_nonneg_left g1 (by positivity)
      _ ≤ B / 2 := by linarith
      _ ≤ B / A / 2 := by linarith
      _ ≤ artanh (B / A) := a1
  · calc artanh (B / A) ≤ 2 * (B / A) := a2
      _ ≤ 2 * (m₀⁻¹ * exp (-((leastClog L - min ε 1) * β))) := by linarith
      _ = 2 / m₀ * exp (-((leastClog L - min ε 1) * β)) := by field_simp
      _ ≤ 2 / m₀ * exp (-((leastClog L - ε) * β)) := mul_le_mul_of_nonneg_left g2 (by positivity)

/-- **The twisted torus's cubes fall when the side doubles**: `Z0(2L) ≤ Z0(L)` and `Z1(2L) ≤ Z1(L)` on the cubes, at every
`β ≥ 0` (`RH.SwapGrowth.sector_le` through `Z0_eq_twistedZ`, `Z1_eq_twistedZ`). -/
theorem cube_sectors_fall (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    RH.TwistedTorus.Z0 (2 * L) β (2 * L) (2 * L) ≤ RH.TwistedTorus.Z0 L β L L ∧
    RH.TwistedTorus.Z1 (2 * L) β (2 * L) (2 * L) ≤ RH.TwistedTorus.Z1 L β L L := by
  rw [RH.TreeStitch.TwistJoins.Z0_eq_twistedZ, RH.TreeStitch.TwistJoins.Z0_eq_twistedZ,
    RH.TreeStitch.TwistJoins.Z1_eq_twistedZ, RH.TreeStitch.TwistJoins.Z1_eq_twistedZ]
  exact ⟨RH.SwapGrowth.sector_le hβ _, RH.SwapGrowth.sector_le hβ _⟩

end swaps

/-! ## 6. The jitter's gain is the cell's exponent -/

section jitter

open Real Filter Topology

/-- **The jitter's gain is the cell's exponent (an identification of constants).** At one doubling the jitter multiplies the weight
of a swap by a factor that tends to `2` to the integral of the cell's density, which is `RH.Clog.doubling`'s
`2⁴ / 2^{∫ 2x(1−x)}`; and the cell's screening `∫₀¹ 2x(1−x)` is `−4 ζ(−1)`. -/
theorem jitter_is_cell {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X) :
    Tendsto (fun L : ℝ => exp (RH.SwapGrowth.jitLog ε X (2 * L) - RH.SwapGrowth.jitLog ε X L)) atTop
        (𝓝 ((2 : ℝ) ^ (∫ x in (0 : ℝ)..1, RH.CellDefect.density 0 0 x))) ∧
    Tendsto (fun L : ℝ => exp (RH.SwapGrowth.jitLog ε X (2 * L) - RH.SwapGrowth.jitLog ε X L)) atTop
        (𝓝 ((2 : ℝ) ^ (4 : ℝ) / 2 ^ (∫ x in (0 : ℝ)..1, 2 * (x * (1 - x))))) ∧
    (((∫ x in (0 : ℝ)..1, 2 * (x * (1 - x)) : ℝ) : ℂ) = -4 * riemannZeta (-1)) := by
  have hg := RH.SwapGrowth.jitter_gain hε hX
  refine ⟨?_, ?_, ?_⟩
  · rw [RH.CellDefect.glue_parts.1]
    exact hg
  · rw [← RH.Clog.doubling, ← RH.SwapGrowth.gain_is_running]
    exact hg
  · have h := RH.SwapGrowth.screening_zeta
    rw [RH.CellDefect.glue_parts.2.2]
    push_cast at h ⊢
    linear_combination (-2 : ℂ) * h

end jitter

end RH.TreeStitch.LinksGauge

end

#print axioms RH.TreeStitch.LinksGauge.cubeZ_eq_sphere
#print axioms RH.TreeStitch.LinksGauge.cube_flux_sectors
#print axioms RH.TreeStitch.LinksGauge.cube_twist_le
#print axioms RH.TreeStitch.LinksGauge.seven_le_of_hyperbolic
#print axioms RH.TreeStitch.LinksGauge.klein_star_minima
#print axioms RH.TreeStitch.LinksGauge.rh_iff_balanced
#print axioms RH.TreeStitch.LinksGauge.zero_balances
#print axioms RH.TreeStitch.LinksGauge.sz_comm
#print axioms RH.TreeStitch.LinksGauge.span_axis
#print axioms RH.TreeStitch.LinksGauge.third_sqrt
#print axioms RH.TreeStitch.LinksGauge.third_of_floor
#print axioms RH.TreeStitch.LinksGauge.rate_of_bounds
#print axioms RH.TreeStitch.LinksGauge.artanh_bounds
#print axioms RH.TreeStitch.LinksGauge.soft_single
#print axioms RH.TreeStitch.LinksGauge.swaps_cube_rate
#print axioms RH.TreeStitch.LinksGauge.cube_sectors_fall
#print axioms RH.TreeStitch.LinksGauge.jitter_is_cell
