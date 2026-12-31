import Vendor.Whole.Dec18.TurokCmHartnollMp.LadderHoles
import Vendor.Whole.Dec24.PrimeLayer.LayerLadder
import Vendor.Whole.Dec25.WeakCoupling.GluedHole
import Vendor.Whole.Dec30.ShannonGravity.RingFlux
import Vendor.Whole.Nov19.HeatRamanujan
import Vendor.Whole.Nov08.FlipTemperature
import Vendor.Whole.Dec24.PlaneJoins.CascadeSpins
import Vendor.Whole.Dec28.RadiationEntropy.ExactEnergy

/-!
# The flip is energy, and Frobenius at every prime is one open hole for each spin axis, and one closed

Tom, 2026-11-08: "the flip is temperature"; 2026-11-16: "the number of spin axes is its holonomy"; 2026-12-30: "yes the spring are the spin axis myers perry blackhole", "prove it for all primes", "it is energy", "whay its h/2",
"so there is cormisc bacgkroudn radaition there is vaccume energy", "This is the bedrock".

**The flip.** Units with `ħ = 1`, so `h = 2π`.
* **`flip_is_half_h`**: the least action that changes the sign of a state is `h/2`; **`two_flips`**: the least that brings it back is `h`.
* **`energy_is_flips`**: at a horizon of surface gravity `κ` the flip of the tree's `flip_pow` is the energy `κ/2` for one thermal period: `h/2`. So the energy is `h/2` times the number of flips in a unit of time, which is `h/2` times the temperature.
* **`vacuum_and_radiation`**: a closed universe of curvature `κ` at the temperature `T`. The vacuum's energy is `√κ/240` and the radiation's, by Stefan and Boltzmann's law, `(π²/30) V T⁴`. They are one number, the constant `1` of `E₄`, seen
  from the two sides of the flip `z ↦ −1/z`: the radiation is the vacuum's energy times `(hT/√κ)⁴` (the tree's `cub_flip`, `scalar_exact`). A scalar's radiation; for light the tree has `light_exact`, with `E₂` beside `E₄`.
* **`heat_between_horizons`**: the same flip exchanges the two horizons of a hole; between the shapes of the two horizons of the axis `j` the energy goes by `p^{4j} = (A₊/A₋)²`.

**The axes.** `D = 2c + 2` is any even dimension; a hole there turns in `c = rotationPlanes D` planes. `p` is any prime. The photon of rank `D` has its Galois representation with no hypothesis (`hasGaloisRep_photon`), and Frobenius at `p`
is `diag(p^e)` on it (`frob_photon_diagonal`).

**What the tree had already.** `RH.PlaneJoins.photonCount_boosts`, `photonCount_cosh`, `photonCount_sum_cosh`, `boosts_that_move` (24 December): at every even rank `2m + 2` and every prime the photon count is `pᵐ` times the traces of `m + 1` boosts,
of which `m` are open holes and one is closed; `spin_vertex_planes`, `spin_vertex_myersPerry`: these are the planes of vacuum holes, at the ranks 8, 16, 24, 32. `GlobalHoles`, `LadderHoles` (18 December): the same from Frobenius at those ranks.
* **`axis_boost`**: the sum of the pair `j`, `λ_j = p^{c−j} + p^{c+j}` (`axisSum`), is `p^c` times the trace of the boost by `p^j` of those theorems.
* `frob_charpoly`: `det(X − Frob_p) = ∏_{j = 0}^{c} (X² − λ_j X + p^{2c})`. `pair_is_hole`: each factor is `(X − 2r₊)(X − 2r₋)` for the hole of mass `λ_j/4` and spin `p^c/2`. `open_iff`, `open_count`: as many are open as there are planes;
  `centre_closed`: the one at `j = 0` is closed and cold.

**What is new on them.**
* **`axis_energy`**: the flip `z ↦ −1/z` in a ring of `N` springs, at the outer horizon of the axis `j`, holds the energy `(2j log p)²/N` at the least, the same in every dimension; at the closed hole, none. `exists_flip`: such links exist.
  `prime_energy`: at the tree's hole of the prime `p` itself, `r₊/r₋ = p`, it is `(log p)²/N`. `areas`: `A₊/A₋ = p^{2j}` at the axis `j`; `outer_shape`: its outer horizon is the shape `i p^j`.
* **`axis_on_exponent`**: `λ_j = p^{c − ½} (p^β + p^{1−β})` at `β = ½ − j`, the tree's `pairSum` of the exponent version. So `j` is how far the axis is from the critical line. `axis_ramanujan`: only the closed hole, `j = 0`,
  meets Ramanujan's bound `λ² ≤ 4p^{2c}`.
* **`glued_axes`**: the open holes, each read as its plaquette (`RH.SharedLink.plane`), are the planes of one Myers–Perry hole in `D` dimensions, with the spins `r/p^j`, and it is warm for `c ≥ 1`.
* **`one_more_axis`**: two dimensions up is the same step on both sides. Frobenius keeps its holes, breathed once (`λ_j ↦ p λ_j`), and gains the pair `(1, p^D)`, the tree's `photon_step`; the Myers–Perry hole keeps its
  spins and gains the plane of that pair, the tree's `glue_plane`.
* **`frobenius_axes`**: the axes at every prime and in every even dimension in one statement: the pairs, their holes, the count, the energy and the glued hole.

**What it teaches.** There is one flip. As a phase it is `h/2`. As a rate it is the temperature. On a universe it exchanges the vacuum's energy with the radiation's. On a hole it exchanges the two horizons, and there the energy it holds is the square
of the axis' distance from the line `Re s = ½`, in units of `2 log p`, over the number of springs. It travels with the wave: a ring that moves keeps its turns (`RH.FluxSum.wave_keeps_flux`), and what survives of a circle of tables is light
(`RH.GravityLaw.FreeString.light_on_tables`).

**Triviality check.** `flip_is_half_h` is that the least positive `S` with `e^{iS} = −1` is `π`; that a phase is an action over `ħ` is the definition used. `energy_is_flips` is algebra in `β = 2π/κ`. `vacuum_and_radiation` is Eisenstein's `E₄(−1/z) = z⁴ E₄(z)`,
as in `scalar_exact`; new is only that it is said with the flip of the ring and `h`. The energy on the ring is `flip_cost` at the areas of the axis. In `glued_axes` that plaquettes glue to a hole is `every_glue_is_a_hole` and would hold for
any plaquettes; what is said is which hole Frobenius gives.

What is not here: how the flip travels, and the `h/2` of a flip that moves on a ring (`Travel.lean`); one number that ties `h/2` to the energy it holds at rest; the temperature of the real sky or the measured energy of the vacuum; the Frobenius of matter (this is the photon); odd `D`.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.FrobeniusAxes

open Finset UpperHalfPlane RH.KerrComplexTime RH.GluedGenus
open RH.ShtukaFamily (photonExps photonCount hasGaloisRep_photon)
open RH.PrimeLayer (prod_photonExps photon_step)
open RH.ShtukaRH (cycL)
open RH.FabricEntropy (area innerArea)
open RH.HalphenFlow (iy)
open RH.BilliardBound (W wel wel_smul)
open RH.RingFlux (flux energies flux_cost flip_cost exists_links)
open RH.SharedLink (plane c0 c0_plane_sq temperature_is_plaquettes glue_plane)
open RH.GravityLaw.MyersPerryVacuum (horizonFn)
open RH.HoleComplexTime (kap)
open RH.FlipTemperature (beta temp)
open RH.RadiationEntropy (cub cub_flip gasEnergy scalar_exact)
open RH.GravityLaw.RootIILimit.Planck (axis axis_S)

/-! ## 1. The flip -/

/-- Planck's constant where `ħ = 1`. -/
def planckH : ℝ := 2 * Real.pi

/-- **The flip is `h/2`**: the least action that changes the sign of a state. -/
theorem flip_is_half_h : IsLeast {S : ℝ | 0 < S ∧ Complex.exp (S * Complex.I) = -1} (planckH / 2) := by
  have e : planckH / 2 = Real.pi := by rw [planckH]; ring
  rw [e]
  refine ⟨⟨Real.pi_pos, Complex.exp_pi_mul_I⟩, fun S hS => ?_⟩
  have h : Real.cos S = -1 := by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hS.2
  by_contra h1
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi hS.1.le le_rfl (not_le.1 h1)
  rw [Real.cos_pi, h] at h2
  exact lt_irrefl _ h2

/-- **Two flips are `h`**: the least action that brings a state back to itself. -/
theorem two_flips : IsLeast {S : ℝ | 0 < S ∧ Complex.exp (S * Complex.I) = 1} planckH := by
  refine ⟨⟨by unfold planckH; positivity, by rw [planckH]; push_cast; exact Complex.exp_two_pi_mul_I⟩, fun S hS => ?_⟩
  have h : Real.cos S = 1 := by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hS.2
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff S).1 h
  have hp := Real.pi_pos
  have h0 : (0 : ℝ) < k := by
    by_contra h1
    have : (k : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h1) (by positivity)
    linarith [hS.1]
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast h0 : (0 : ℤ) < k)
  rw [planckH, ← hk]
  nlinarith

/-- **The energy is the flips**: at a horizon of surface gravity `k` the phase of `flip_pow` has the energy `k/2` and changes sign once in a thermal period; that is the action `h/2`, and the energy is `h/2` times the rate of the flips, which is `h/2`
times the temperature. -/
theorem energy_is_flips {k : ℝ} (hk : k ≠ 0) :
    Complex.exp (Complex.I * ((k / 2 : ℝ) : ℂ) * ((beta k : ℝ) : ℂ)) = -1 ∧ k / 2 * beta k = planckH / 2 ∧ k / 2 = planckH / 2 * (1 / beta k) ∧ k / 2 = planckH / 2 * temp k := by
  have hp := Real.pi_pos.ne'
  refine ⟨by simpa using RH.FlipTemperature.flip_pow hk 1, ?_, ?_, ?_⟩ <;> unfold planckH
  · unfold beta; field_simp
  · unfold beta; field_simp
  · unfold temp; field_simp

/-- **The vacuum's energy and the radiation's are one number, on the two sides of the flip.** A scalar's radiation at the temperature `T` on a closed universe of curvature `κ`, with the vacuum's energy `√κ/240`. At the shape `y = √κ/(hT)` the whole
is the vacuum's energy times `E₄`; the flip takes `y` to `1/y`; on the other side the whole is the vacuum's energy over `y⁴` times `E₄`; and the vacuum's energy over `y⁴` is Stefan and Boltzmann's law. -/
theorem vacuum_and_radiation {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hy : 0 < √κ / (planckH * T)) :
    gasEnergy 1 0 0 κ T + √κ / 240 = √κ / 240 * (1 + 240 * cub (√κ / (planckH * T))) ∧
      ModularGroup.S • axis (√κ / (planckH * T)) hy = axis (1 / (√κ / (planckH * T))) (one_div_pos.2 hy) ∧
      √κ / 240 * (1 + 240 * cub (√κ / (planckH * T))) = √κ / 240 / (√κ / (planckH * T)) ^ 4 * (1 + 240 * cub (1 / (√κ / (planckH * T)))) ∧
      √κ / 240 / (√κ / (planckH * T)) ^ 4 = Real.pi ^ 2 / 30 * (2 * Real.pi ^ 2 / (κ * √κ)) * T ^ 4 := by
  have hs := Real.sqrt_pos.2 hκ
  have hs2 : κ = √κ ^ 2 := (Real.sq_sqrt hκ.le).symm
  have hp := Real.pi_pos
  have h1 : √κ / 240 * (1 + 240 * cub (√κ / (planckH * T))) = √κ / 240 / (√κ / (planckH * T)) ^ 4 * (1 + 240 * cub (1 / (√κ / (planckH * T)))) := by
    rw [cub_flip hy]; ring
  have h2 : √κ / 240 / (√κ / (planckH * T)) ^ 4 = Real.pi ^ 2 / 30 * (2 * Real.pi ^ 2 / (κ * √κ)) * T ^ 4 := by
    have hs3 : κ * √κ = √κ ^ 3 := by nth_rewrite 1 [hs2]; ring
    rw [hs3]; unfold planckH; field_simp; try ring
  refine ⟨?_, axis_S _ hy, h1, h2⟩
  rw [h1, h2, scalar_exact hκ hT, one_div_div, planckH]

/-! ## 2. The pairs of Frobenius -/

/-- The sum of the pair `(p^{c−j}, p^{c+j})`. -/
def axisSum (p c j : ℕ) : ℕ := p ^ (c - j) + p ^ (c + j)

/-- The mass of its hole. -/
def holeM (p c j : ℕ) : ℝ := (axisSum p c j : ℝ) / 4

/-- The spin of its hole, the same for all the pairs. -/
def holeA (p c : ℕ) : ℝ := √((p : ℝ) ^ (2 * c)) / 2

theorem centre_eq (c : ℕ) : (2 * c + 2) / 2 - 1 = c := by omega

theorem planes_eq (c : ℕ) : rotationPlanes (2 * c + 2) = c := by unfold rotationPlanes; omega

/-- The photon's circles, taken in pairs about the centre. -/
theorem prod_pairs {M : Type*} [CommMonoid M] (c : ℕ) (f : ℕ → M) :
    ∏ i : Fin (2 * c + 2), f (photonExps (2 * c + 2) i) = ∏ j ∈ range (c + 1), (f (c - j) * f (c + j)) := by
  have h1 : 2 * c + 2 - 1 = c + (c + 1) := by omega
  have h2 : ∏ j ∈ range (c + 1), f (c - j) = ∏ j ∈ range (c + 1), f j := by simpa using prod_range_reflect f (c + 1)
  rw [prod_photonExps _ (by omega), centre_eq, h1, prod_range_add, prod_mul_distrib, h2, prod_range_succ (fun j => f j) c, mul_right_comm]

section
open Polynomial

/-- **Frobenius at `p` is `c + 1` pairs**: its characteristic polynomial on the photon of dimension `D = 2c + 2`. -/
theorem frob_charpoly (c ℓ : ℕ) [Fact ℓ.Prime] {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hpl : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) :
    (diagCyc ℓ (photonExps (2 * c + 2)) σ : Matrix (Fin (2 * c + 2)) (Fin (2 * c + 2)) (PadicAlgCl ℓ)).charpoly =
      ∏ j ∈ range (c + 1), (X ^ 2 - C ((axisSum p c j : ℕ) : PadicAlgCl ℓ) * X + C ((p : PadicAlgCl ℓ) ^ (2 * c))) := by
  rw [RH.LadderHoles.frob_photon_diagonal _ _ hp hpl hσ, Matrix.charpoly_diagonal, prod_pairs c fun e => X - C ((p : PadicAlgCl ℓ) ^ e)]
  refine prod_congr rfl fun j hj => ?_
  have hj' : j ≤ c := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have e : (p : PadicAlgCl ℓ) ^ (2 * c) = (p : PadicAlgCl ℓ) ^ (c - j) * (p : PadicAlgCl ℓ) ^ (c + j) := by rw [← pow_add]; congr 1; omega
  rw [e, axisSum, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, C_add, C_mul]
  ring

end

/-! ## 3. Each pair is a hole -/

variable {p c j : ℕ}

theorem pair_mul (hj : j ≤ c) : (p : ℝ) ^ (c - j) * (p : ℝ) ^ (c + j) = ((p : ℝ) ^ c) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; omega

theorem holeA_eq (p c : ℕ) : holeA p c = (p : ℝ) ^ c / 2 := by rw [holeA, RH.LadderHoles.sqrt_pow_two_mul (Nat.cast_nonneg p)]

theorem holeM_eq (p c j : ℕ) : holeM p c j = ((p : ℝ) ^ (c - j) + (p : ℝ) ^ (c + j)) / 4 := by rw [holeM, axisSum]; push_cast; rfl

theorem holeA_pos (hp : 1 < p) (c : ℕ) : 0 < holeA p c := by
  have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [holeA_eq]; positivity

theorem D_eq (hp : 1 < p) (hj : j ≤ c) : D (holeM p c j) (holeA p c) = ((p : ℝ) ^ (c + j) - (p : ℝ) ^ (c - j)) / 4 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  have h1 : (p : ℝ) ^ (c - j) ≤ (p : ℝ) ^ (c + j) := pow_le_pow_right₀ hp' (by omega)
  have e : holeM p c j ^ 2 - holeA p c ^ 2 = (((p : ℝ) ^ (c + j) - (p : ℝ) ^ (c - j)) / 4) ^ 2 := by
    rw [holeM_eq, holeA_eq]; linear_combination (1 / 4 : ℝ) * pair_mul (p := p) hj
  rw [D, e, Real.sqrt_sq (by linarith)]

/-- The outer horizon is half the larger Frobenius number. -/
theorem outer_eq (hp : 1 < p) (hj : j ≤ c) : rp (holeM p c j) (holeA p c) = (p : ℝ) ^ (c + j) / 2 := by rw [rp, D_eq hp hj, holeM_eq]; ring

/-- The inner horizon is half the smaller. -/
theorem inner_eq (hp : 1 < p) (hj : j ≤ c) : rm (holeM p c j) (holeA p c) = (p : ℝ) ^ (c - j) / 2 := by rw [rm, D_eq hp hj, holeM_eq]; ring

/-- **Each pair is a hole**: the two numbers are its doubled horizons. -/
theorem pair_is_hole (hp : 1 < p) (hj : j ≤ c) (x : ℝ) :
    x ^ 2 - (axisSum p c j : ℕ) * x + (p : ℝ) ^ (2 * c) = (x - 2 * rp (holeM p c j) (holeA p c)) * (x - 2 * rm (holeM p c j) (holeA p c)) := by
  rw [outer_eq hp hj, inner_eq hp hj, axisSum, mul_comm 2 c, pow_mul, ← pair_mul hj]; push_cast; ring

/-- **The hole of the pair `j` is open, its spin below its mass, exactly for `j ≥ 1`.** -/
theorem open_iff (hp : 1 < p) (hj : j ≤ c) : holeA p c < holeM p c j ↔ 0 < j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  constructor
  · intro h
    refine Nat.pos_of_ne_zero fun h0 => ?_
    subst h0
    rw [holeA_eq, holeM_eq] at h
    simp only [Nat.sub_zero, Nat.add_zero] at h
    linarith
  · intro h
    have h1 : (p : ℝ) ^ (c - j) < (p : ℝ) ^ (c + j) := pow_lt_pow_right₀ (by exact_mod_cast hp) (by omega)
    have h2 := pair_mul (p := p) hj
    have h3 : (0 : ℝ) < (p : ℝ) ^ (c - j) := by positivity
    have h4 : (2 * (p : ℝ) ^ c) ^ 2 < ((p : ℝ) ^ (c - j) + (p : ℝ) ^ (c + j)) ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.2 h1)]
    have h5 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h4
    rw [holeA_eq, holeM_eq]; linarith

/-- **There are as many open holes as spin axes**: `boosts_that_move`, on the holes of Frobenius. -/
theorem open_count (hp : 1 < p) (c : ℕ) : {j ∈ range (c + 1) | 0 < D (holeM p c j) (holeA p c)}.card = rotationPlanes (2 * c + 2) := by
  have e : {j ∈ range (c + 1) | 0 < D (holeM p c j) (holeA p c)} = Ico 1 (c + 1) := by
    ext j
    rw [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, h1⟩
      subst h0
      rw [D_eq hp (Nat.zero_le c)] at h2
      simp at h2
    · rintro ⟨h1, h2⟩
      exact ⟨h2, D_pos ((open_iff hp (by omega)).2 h1) (holeA_pos hp c).le⟩
  rw [e, Nat.card_Ico, planes_eq]; omega

/-- **The hole at the centre is closed and cold.** -/
theorem centre_closed (hp : 1 < p) (c : ℕ) : holeM p c 0 = holeA p c ∧ rp (holeM p c 0) (holeA p c) = rm (holeM p c 0) (holeA p c) ∧ kp (holeM p c 0) (holeA p c) = 0 := by
  have h : rp (holeM p c 0) (holeA p c) = rm (holeM p c 0) (holeA p c) := by rw [outer_eq hp (Nat.zero_le c), inner_eq hp (Nat.zero_le c)]; rfl
  refine ⟨?_, h, by rw [kp, h, sub_self, zero_div]⟩
  rw [holeM_eq, holeA_eq]; simp only [Nat.sub_zero, Nat.add_zero]; ring

/-- **The pair `j` is the boost by `p^j`** of `RH.PlaneJoins.photonCount_boosts` and `boosts_that_move`. -/
theorem axis_boost (hp : 1 < p) (hj : j ≤ c) : (axisSum p c j : ℝ) = (p : ℝ) ^ c * (RH.PlaneJoins.boostMat ((p : ℝ) ^ j)).trace := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h : (p : ℝ) ^ c = (p : ℝ) ^ (c - j) * (p : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [RH.PlaneJoins.boostMat_trace, axisSum, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, pow_add, h]
  field_simp; ring

/-- **The axis `j` is the tree's pair at `β = ½ − j`**: it is `j` away from the critical line. -/
theorem axis_on_exponent (hp : 1 < p) (hj : j ≤ c) : (axisSum p c j : ℝ) = (p : ℝ) ^ ((c : ℝ) - 1 / 2) * RH.HeatRamanujan.pairSum p (1 / 2 - j) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [RH.HeatRamanujan.pairSum, mul_add, ← Real.rpow_add hp0, ← Real.rpow_add hp0, show (c : ℝ) - 1 / 2 + (1 / 2 - j) = ((c - j : ℕ) : ℝ) by rw [Nat.cast_sub hj]; ring,
    show (c : ℝ) - 1 / 2 + (1 - (1 / 2 - j)) = ((c + j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, Real.rpow_natCast, axisSum]
  push_cast; rfl

/-- **Only the closed hole meets Ramanujan's bound**: `pairSum_sq_le_iff`, that the bound holds exactly on the line `β = ½`. -/
theorem axis_ramanujan (hp : 1 < p) (hj : j ≤ c) : (axisSum p c j : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ (2 * c) ↔ j = 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne'
  have e : ((p : ℝ) ^ ((c : ℝ) - 1 / 2)) ^ 2 * p = (p : ℝ) ^ (2 * c) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((c : ℝ) - 1 / 2)) 2, ← Real.rpow_mul hp0.le]
    nth_rewrite 2 [← Real.rpow_one (p : ℝ)]
    rw [← Real.rpow_add hp0, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hk : 0 < ((p : ℝ) ^ ((c : ℝ) - 1 / 2)) ^ 2 := by positivity
  have h := RH.HeatRamanujan.pairSum_sq_le_iff hp0 hp1 (1 / 2 - (j : ℝ))
  rw [axis_on_exponent hp hj, mul_pow, ← e, show 4 * (((p : ℝ) ^ ((c : ℝ) - 1 / 2)) ^ 2 * p) = ((p : ℝ) ^ ((c : ℝ) - 1 / 2)) ^ 2 * (4 * p) by ring, mul_le_mul_iff_right₀ hk, h]
  constructor
  · intro h1; exact_mod_cast (by linarith : (j : ℝ) = 0)
  · rintro rfl; simp

/-! ## 4. The energy on the ring -/

/-- The outer horizon of the axis `j` is the shape `i p^j`, whatever the dimension. -/
theorem outer_shape (hp : 1 < p) (hj : j ≤ c) : rp (holeM p c j) (holeA p c) / holeA p c = (p : ℝ) ^ j := by
  have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [outer_eq hp hj, holeA_eq, pow_add]; field_simp

theorem outer_pos (hp : 1 < p) (hj : j ≤ c) : 0 < rp (holeM p c j) (holeA p c) / holeA p c := by
  have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [outer_shape hp hj]; positivity

/-- **The areas of the horizons of the axis `j` are in the ratio `p^{2j}`.** -/
theorem areas (hp : 1 < p) (h0 : 0 < j) (hj : j ≤ c) : area (holeM p c j) (holeA p c) / innerArea (holeM p c j) (holeA p c) = (p : ℝ) ^ (2 * j) := by
  have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [RH.HoleComplexTime.area_ratio ((open_iff hp hj).2 h0) (holeA_pos hp c), outer_eq hp hj, inner_eq hp hj, show c + j = (c - j) + 2 * j by omega, pow_add]
  field_simp

variable {n : ℕ}

/-- There are links whose flux is the flip `z ↦ −1/z`. -/
theorem exists_flip (n : ℕ) : ∃ ℓ : Fin (n + 1) → W, ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z := by
  obtain ⟨ℓ, h⟩ := exists_links n (wel (RH.GravityLaw.BianchiNine.glZ ModularGroup.S))
  exact ⟨ℓ, fun z => by rw [h, wel_smul, (RH.GravityLaw.WallCrossing.S_generator z).2.2.1]⟩

/-- **The energy of the flip on a spin axis at the prime `p`**: in a ring of `N = n + 1` springs, at the outer horizon of the axis `j`, the flip holds `(2j log p)²/N` at the least; at the closed hole, `j = 0`, nothing. -/
theorem axis_energy (hp : 1 < p) (hj : j ≤ c) {ℓ : Fin (n + 1) → W} (hℓ : ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) :
    IsLeast (energies ℓ (iy (rp (holeM p c j) (holeA p c) / holeA p c) (outer_pos hp hj))) ((2 * j * Real.log p) ^ 2 / (n + 1)) := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    have h := flux_cost ℓ (iy (rp (holeM p c 0) (holeA p c) / holeA p c) (outer_pos hp hj))
    rw [hℓ, RH.HoleComplexTime.S_iy (outer_pos hp hj) (outer_pos hp hj) (by rw [outer_shape hp hj]; simp), dist_self] at h
    simpa using h
  · have h := flip_cost hℓ ((open_iff hp hj).2 h0) (holeA_pos hp c)
    rw [areas hp h0 hj, Real.log_pow] at h
    simpa using h

/-- **At the hole of the prime `p` itself**, `r₊/r₋ = p`, the flip holds `(log p)²/N`. -/
theorem prime_energy (hp : 1 < p) {ℓ : Fin (n + 1) → W} (hℓ : ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) (h : √(p : ℝ) / 2 < ((p : ℝ) + 1) / 4) (ha : 0 < √(p : ℝ) / 2) :
    IsLeast (energies ℓ (iy (rp (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2) / (√(p : ℝ) / 2)) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha))) (Real.log p ^ 2 / (n + 1)) := by
  have h1 := flip_cost hℓ h ha
  rwa [RH.HoleComplexTime.area_ratio h ha, RH.KerrDoubling.rung_horizon_ratio (by exact_mod_cast hp)] at h1

/-- **Between the shapes of the two horizons of the axis `j`** the energy of the vacuum with its radiation goes by `p^{4j}`, the square of the ratio of the areas. -/
theorem heat_between_horizons (hp : 1 < p) (h0 : 0 < j) (hj : j ≤ c) :
    1 + 240 * cub (rm (holeM p c j) (holeA p c) / holeA p c) =
      (area (holeM p c j) (holeA p c) / innerArea (holeM p c j) (holeA p c)) ^ 2 * (1 + 240 * cub (rp (holeM p c j) (holeA p c) / holeA p c)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hA := holeA_pos hp c
  have e : rm (holeM p c j) (holeA p c) / holeA p c = 1 / (p : ℝ) ^ j := by
    have h := RH.HoleComplexTime.points_mul ((open_iff hp hj).2 h0).le hA
    rw [outer_shape hp hj] at h
    rw [eq_div_iff (by positivity), mul_comm]; exact h
  rw [e, outer_shape hp hj, areas hp h0 hj, cub_flip (show (0 : ℝ) < (p : ℝ) ^ j by positivity)]
  field_simp; ring

/-- The hole of a prime is open. -/
theorem prime_open (hp : 1 < p) : √(p : ℝ) / 2 < ((p : ℝ) + 1) / 4 ∧ 0 < √(p : ℝ) / 2 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (by linarith)
  have h3 : 1 < √(p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; simpa using h1
  constructor <;> nlinarith [sq_pos_of_pos (sub_pos.2 h3)]

/-! ## 5. Glued, they are the Myers–Perry hole of the dimension -/

/-- The spins of the hole with its horizon at `r` whose planes are the open pairs, from the outermost axis `c` in to the axis `1`. -/
def axisSpin (p c : ℕ) (r : ℝ) (k : Fin c) : ℝ := r / (p : ℝ) ^ (c - (k : ℕ))

/-- Its mass parameter. -/
def axisMass (p c : ℕ) (r : ℝ) : ℝ := (∏ k, (r ^ 2 + axisSpin p c r k ^ 2)) / r

/-- The share of the axis `j` in the temperature. -/
def warmth (p j : ℕ) : ℝ := (p : ℝ) ^ (2 * j) / ((p : ℝ) ^ (2 * j) + 1)

theorem horizon_at {r : ℝ} (hr : 0 < r) (p c : ℕ) : horizonFn (axisMass p c r) (axisSpin p c r) r = 0 := by
  unfold horizonFn axisMass; field_simp; ring

/-- A plane does not see the size of the hole. -/
theorem plane_scale {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (a : ℝ) : plane (t * r) (mul_pos ht hr).ne' (t * a) = plane r hr.ne' a := by
  have e : √((t * r) ^ 2 + (t * a) ^ 2) = t * √(r ^ 2 + a ^ 2) := by
    rw [show (t * r) ^ 2 + (t * a) ^ 2 = t ^ 2 * (r ^ 2 + a ^ 2) by ring, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  simp only [plane, e, mul_div_mul_left _ _ ht.ne']

theorem rp_pos (hp : 1 < p) (hj : j ≤ c) : 0 < rp (holeM p c j) (holeA p c) := by
  have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [outer_eq hp hj]; positivity

/-- **The plane of the spin `r/p^j` is the plane of the hole of the pair `j`.** -/
theorem plane_of_pair (hp : 1 < p) (hj : j ≤ c) {r : ℝ} (hr : 0 < r) :
    plane r hr.ne' (r / (p : ℝ) ^ j) = plane (rp (holeM p c j) (holeA p c)) (rp_pos hp hj).ne' (holeA p c) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hR := rp_pos hp hj
  have h := plane_scale hr (div_pos hR hr) (r / (p : ℝ) ^ j)
  have e1 : rp (holeM p c j) (holeA p c) / r * r = rp (holeM p c j) (holeA p c) := div_mul_cancel₀ _ hr.ne'
  have e2 : rp (holeM p c j) (holeA p c) / r * (r / (p : ℝ) ^ j) = holeA p c := by
    have h1 := outer_shape hp hj
    rw [div_eq_iff (holeA_pos hp c).ne'] at h1
    rw [h1]; field_simp
  simp only [e1, e2] at h
  exact h.symm

theorem c0_axis (hp : 1 < p) (j : ℕ) {r : ℝ} (hr : 0 < r) : c0 (plane r hr.ne' (r / (p : ℝ) ^ j)) ^ 2 = warmth p j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [c0_plane_sq, warmth, mul_comm 2 j, pow_mul]; field_simp

theorem warmth_gt (hp : 1 < p) (h0 : 0 < j) : 1 / 2 < warmth p j := by
  have hp0 : (1 : ℝ) < p := by exact_mod_cast hp
  have h1 : (1 : ℝ) < (p : ℝ) ^ (2 * j) := one_lt_pow₀ hp0 (by omega)
  rw [warmth, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

/-- The temperature of the glued hole, summed over its axes. -/
theorem temperature (hp : 1 < p) (c : ℕ) {r : ℝ} (hr : 0 < r) : kap (axisMass p c r) (axisSpin p c r) r * r + 1 / 2 = ∑ k : Fin c, warmth p (c - k) := by
  rw [temperature_is_plaquettes _ _ hr.ne' (horizon_at hr p c)]
  exact sum_congr rfl fun k _ => c0_axis hp _ hr

/-- **The open pairs of Frobenius, glued, are one Myers–Perry hole in `D = 2c + 2` dimensions**: one plane for each, and it is warm as soon as there is one. -/
theorem glued_axes (hp : 1 < p) (c : ℕ) {r : ℝ} (hr : 0 < r) :
    horizonFn (axisMass p c r) (axisSpin p c r) r = 0 ∧
      (∀ k : Fin c, plane r hr.ne' (axisSpin p c r k) = plane (rp (holeM p c (c - k)) (holeA p c)) (rp_pos hp (Nat.sub_le c k)).ne' (holeA p c)) ∧
      kap (axisMass p c r) (axisSpin p c r) r * r + 1 / 2 = ∑ k : Fin c, warmth p (c - k) ∧
      (0 < c → 0 < kap (axisMass p c r) (axisSpin p c r) r) := by
  refine ⟨horizon_at hr p c, fun k => plane_of_pair hp (Nat.sub_le c k) hr, temperature hp c hr, fun hc => ?_⟩
  have h := temperature hp c hr
  have h1 : warmth p (c - ((⟨0, hc⟩ : Fin c) : ℕ)) ≤ ∑ k : Fin c, warmth p (c - k) :=
    single_le_sum (f := fun k : Fin c => warmth p (c - k)) (fun k _ => by
      have h2 := k.2
      linarith [warmth_gt hp (show 0 < c - (k : ℕ) by omega)]) (mem_univ _)
  have h2 := warmth_gt hp (show 0 < c - ((⟨0, hc⟩ : Fin c) : ℕ) by simpa using hc)
  exact (mul_pos_iff_of_pos_right hr).1 (by linarith)

/-- **Two dimensions up is one more axis, on both sides.** Frobenius: the old pairs are breathed once and the pair `(1, p^D)` is new; this is `photon_step` on the `L`-function. The Myers–Perry hole: the old spins stay and the
plane of the new pair is glued on; this is `glue_plane`. -/
theorem one_more_axis (hp : 1 < p) (c : ℕ) {r : ℝ} (hr : 0 < r) :
    (∀ j ≤ c, axisSum p (c + 1) j = p * axisSum p c j) ∧ axisSum p (c + 1) (c + 1) = 1 + p ^ (2 * c + 2) ∧
      (∀ s : ℂ, cycL (photonExps (2 * c + 2 + 2)) s = riemannZeta s * cycL (photonExps (2 * c + 2)) (s - 1) * riemannZeta (s - (2 * c + 2 : ℕ))) ∧
      axisSpin p (c + 1) r = Fin.cons (r / (p : ℝ) ^ (c + 1)) (axisSpin p c r) ∧
      kap (axisMass p (c + 1) r) (axisSpin p (c + 1) r) r * r = kap (axisMass p c r) (axisSpin p c r) r * r + warmth p (c + 1) := by
  have hs : axisSpin p (c + 1) r = Fin.cons (r / (p : ℝ) ^ (c + 1)) (axisSpin p c r) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [axisSpin]
    · simp only [axisSpin, Fin.cons_succ, Fin.val_succ]
      congr 2; omega
  refine ⟨fun j hj => ?_, ?_, fun s => photon_step (by omega) s, hs, ?_⟩
  · rw [axisSum, axisSum, show c + 1 - j = (c - j) + 1 by omega, show c + 1 + j = (c + j) + 1 by omega, pow_succ, pow_succ]; ring
  · rw [axisSum, Nat.sub_self, pow_zero]; congr 2; omega
  · have h0 := horizon_at hr p (c + 1)
    rw [hs] at h0 ⊢
    rw [(glue_plane _ _ _ _ hr.ne' (horizon_at hr p c) h0).1, c0_axis hp _ hr]

/-! ## 6. The theorem -/

/-- **Frobenius at every prime, in every even dimension `D = 2c + 2`, is one open hole for each spin axis and one closed.** The photon of rank `D` has its Galois representation; Frobenius at `p` on it is `c + 1` pairs, each the two
horizons of a hole; the open ones are as many as the planes a hole turns in in `D` dimensions, and the last is closed and cold; the flip on the axis `j` holds the energy `(2j log p)²/N` on a ring of `N` springs, nothing at the
closed one; and glued the open ones are a Myers–Perry hole in `D` dimensions, one plane for each. -/
theorem frobenius_axes {p : ℕ} (hp : p.Prime) (c : ℕ) :
    HasGaloisRep (2 * c + 2) (fun q => (photonCount (2 * c + 2) q : ℚ)) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup ℚ), p ≠ ℓ → IsFrobeniusAt σ p →
        (diagCyc ℓ (photonExps (2 * c + 2)) σ : Matrix (Fin (2 * c + 2)) (Fin (2 * c + 2)) (PadicAlgCl ℓ)).charpoly =
          ∏ j ∈ range (c + 1), (Polynomial.X ^ 2 - Polynomial.C ((axisSum p c j : ℕ) : PadicAlgCl ℓ) * Polynomial.X + Polynomial.C ((p : PadicAlgCl ℓ) ^ (2 * c)))) ∧
      (∀ j ≤ c, ∀ x : ℝ, x ^ 2 - (axisSum p c j : ℕ) * x + (p : ℝ) ^ (2 * c) = (x - 2 * rp (holeM p c j) (holeA p c)) * (x - 2 * rm (holeM p c j) (holeA p c))) ∧
      {j ∈ range (c + 1) | 0 < D (holeM p c j) (holeA p c)}.card = rotationPlanes (2 * c + 2) ∧
      (rp (holeM p c 0) (holeA p c) = rm (holeM p c 0) (holeA p c) ∧ kp (holeM p c 0) (holeA p c) = 0) ∧
      (∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ (j : ℕ) (hj : j ≤ c),
        IsLeast (energies ℓ (iy (rp (holeM p c j) (holeA p c) / holeA p c) (outer_pos hp.one_lt hj))) ((2 * j * Real.log p) ^ 2 / (n + 1))) ∧
      (∀ (r : ℝ) (hr : 0 < r), horizonFn (axisMass p c r) (axisSpin p c r) r = 0 ∧
        ∀ k : Fin c, plane r hr.ne' (axisSpin p c r k) = plane (rp (holeM p c (c - k)) (holeA p c)) (rp_pos hp.one_lt (Nat.sub_le c k)).ne' (holeA p c)) :=
  ⟨hasGaloisRep_photon _ (by omega), fun ℓ _ _ hpl hσ => frob_charpoly c ℓ hp hpl hσ, fun _ hj x => pair_is_hole hp.one_lt hj x, open_count hp.one_lt c, (centre_closed hp.one_lt c).2,
    fun _ _ hℓ _ hj => axis_energy hp.one_lt hj hℓ, fun _ hr => ⟨(glued_axes hp.one_lt c hr).1, (glued_axes hp.one_lt c hr).2.1⟩⟩

end RH.FrobeniusAxes

end
