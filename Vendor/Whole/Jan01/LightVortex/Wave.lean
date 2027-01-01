import Vendor.Whole.Jan01.LightVortex.Triangle
import Vendor.Whole.Dec30.ShannonGravity.RingFlux
import Vendor.Whole.Dec31.ThesisCh7.GoldenDet

/-!
# The electron is a wave of the lattice: the golden wave of the Möbius ring, 107 hops long

Tom, 2027-01-01: "we have this, search the lean properly", "the electron is a harmonic on the lattice, a defective and leaky particle, why electron, muon and tau more describe the lattice vs a particle", "it's a wave", "we have so much wave work".

`Triangle.lean` compared the electron with the spin of one hole. That was the wrong thing to compare. It is a wave of the whole lattice, and the tree had the parts.

**What the tree had**, used by name:
* the Möbius ring of five and its golden plane, where a hop is the Fibonacci matrix (`RH.OpenEnd.Pentagon.mobius_plane`, `twisted_spectrum`), and the electron's ring at 197 is that ring, twice (`electron_ring_is_mobius`);
* a ring of points of space, each with its own hole for a shape, joined by springs, and the flux that one comes back moved by; the golden ladder is one flux, the half loop, wound `r` times, and the rung 107 is one of them (`RH.RingFlux.every_rung`, `rung_107`, `chi_half`);
* the thesis's mass `m_Pl φ^{−107} √(25/27)`, whose 107 counts closed walks at 197, whose 5 is the electron's own mass there, and whose 27 is the vacuum's determinant (`RH.Pauli.depth_is_197`, `electron_bare`, `vac_det`);
* the golden wave of the vacuum, and that no such wave is at the three lepton levels (`RH.ThesisCh7.GoldenDet.lepton_dets`).

**1. The wave.** **`gold_hops`**: on the Möbius ring there is a wave that each hop makes smaller by `φ` and turns over in sign. **`electron_is_a_wave`**: after 107 hops it is the thesis's electron mass, in Planck's, over the electron's own `5/√27`, with the sign `−1`.

**2. The ring of holes.** **`one_step`**: the hop on the golden plane and the half loop of the flux are one matrix, in two orders of the basis. **`ring_of_holes`**: a ring of holes that carries the flux of the rung 107 turns a state over in sign once round, because 107 is odd; it costs `(214 log φ)²/N`, and no shape of the ring costs less.

**3. Three defects of one lattice.** **`vacuum_closes`**: at 167 the golden wave closes, `det(1 − B − B²) = 0`. **`leptons_miss`**: at 197, 263 and 349 it does not, by `−319`, `142351` and `7684864`. This is the thesis's "mass is the failure of the golden closure" (ch. 7, §7.3.1).

**What it teaches.** The small number `φ^{−107}` is the shrinking side of a stretch, wound 107 times, with the Möbius sign: the blow-down of the golden ladder. So to the question whether the electron is a blow-down, the answer on this ladder is yes: its mass is.

**What does not come out.** Why the mass should be the amplitude of this wave, and why the count of walks at 197 should be the number of hops: both are the thesis's reading. The electron's own wave at 197 has the value `−2` on the ring, and not the golden one; they are two waves of one ring. The muon and the tau are not whole numbers of hops (the thesis has `144/13` and `305/18`). The numbers of part 3 grow with the mass and are not the masses.

**Triviality check.** `gold_hops` is an eigenvector of a five-by-five matrix. The content is that the ring is the electron's (`electron_ring_is_mobius`), the matrix is the flux's, and the number of hops is a count of the electron's network.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Real RH.OpenEnd.Pentagon
open scoped Matrix

/-- The golden wave of the Möbius ring that grows small. -/
def goldWave : Fin 5 → ℝ := ![0, 1, 1 - goldenRatio, 1 - goldenRatio, 1]

theorem goldWave_ne : goldWave ≠ 0 := fun h => by have := congrFun h 1; simp [goldWave] at this

theorem conj_eq : 1 - goldenRatio = -goldenRatio⁻¹ := by
  have k : goldenRatio * (goldenRatio - 1) = 1 := by linear_combination goldenRatio_sq
  rw [inv_eq_of_mul_eq_one_right k]; ring

/-- **One hop makes it smaller by `φ` and turns it over.** -/
theorem gold_hop : rim (-1 : ℝ) *ᵥ goldWave = (-goldenRatio⁻¹) • goldWave := by
  have h := goldenRatio_sq
  rw [← conj_eq]
  ext i
  fin_cases i <;> simp [rim, goldWave, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> nlinarith

/-- **After `n` hops it is `(−1)ⁿ φ^{−n}` of itself.** -/
theorem gold_hops (n : ℕ) : rim (-1 : ℝ) ^ n *ᵥ goldWave = ((-1) ^ n * (goldenRatio ^ n)⁻¹) • goldWave := by
  have e : ∀ n : ℕ, rim (-1 : ℝ) ^ n *ᵥ goldWave = (-goldenRatio⁻¹) ^ n • goldWave := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, gold_hop, smul_smul, pow_succ]
  rw [e, neg_pow, inv_pow]

/-- **The electron's mass is the golden wave of the Möbius ring after 107 hops**, turned over in sign: in Planck's mass, over the electron's own `5/√27`. And 107 is the count of closed walks on the electron's network. -/
theorem electron_is_a_wave {G : ℝ} (hG : 0 < G) : rim (-1 : ℝ) ^ 107 *ᵥ goldWave = (-(RH.Pauli.rungMass G * √G / √(25 / 27))) • goldWave ∧
    (107 : ℤ) = 2 * (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197 ^ 2).trace + (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197).trace := by
  refine ⟨?_, RH.Pauli.depth_is_197.1⟩
  have s : √G ≠ 0 := (sqrt_pos.2 hG).ne'
  have r : √(25 / 27 : ℝ) ≠ 0 := by positivity
  rw [gold_hops, RH.Pauli.rungMass]
  congr 1
  generalize (goldenRatio ^ 107)⁻¹ = X
  rw [Odd.neg_one_pow (by decide)]
  field_simp

/-! ## The ring of holes -/

/-- **The hop on the golden plane and the half loop of the flux are one matrix.** -/
theorem one_step : !![0, 1; 1, 0] * F * !![0, 1; 1, 0] = (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two]

open RH.RingFlux RH.BilliardBound RH.GravityLaw.UnfoldedLattice in
/-- **A ring of holes with the flux of the rung 107**: once round, a state has changed its sign; and the ring costs `(214 log φ)²/N`, for the best of all shapes. -/
theorem ring_of_holes {n : ℕ} {ℓ : Fin (n + 1) → W} (h : flux ℓ = half ^ 107) :
    chi (flux ℓ) = -1 ∧ IsLeast {E | ∃ y : Fin (n + 1) → UpperHalfPlane, couplingLink ℓ y = E} ((214 * log goldenRatio) ^ 2 / (n + 1)) := by
  refine ⟨?_, (rung_107 h).2⟩
  have e : ∀ k : ℕ, chi (half ^ k) = (-1) ^ k := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact chi_one
    | succ k ih => rw [pow_succ, chi_mul, ih, chi_half, pow_succ]
  rw [h, e]; exact Odd.neg_one_pow (by decide)

/-! ## Three defects of one lattice -/

open RH.Connect.BrandtGolden in
/-- **In the vacuum the golden wave closes.** -/
theorem vacuum_closes : (1 - brandt167 - brandt167 ^ 2).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨gold1, by decide +kernel, by decide +kernel⟩

/-- **At the three lepton levels it does not.** -/
theorem leptons_miss :
    (1 - RH.ThesisCh4.Cascade.Bm RH.FillM8.c197 - RH.ThesisCh4.Cascade.Bm RH.FillM8.c197 ^ 2).det ≠ 0 ∧
      (1 - RH.ThesisCh4.Cascade.Bm RH.FillM8.c263 - RH.ThesisCh4.Cascade.Bm RH.FillM8.c263 ^ 2).det ≠ 0 ∧
      (1 - RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349 - RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349 ^ 2).det ≠ 0 := by
  obtain ⟨a, b, c, -⟩ := RH.ThesisCh7.GoldenDet.lepton_dets
  refine ⟨?_, ?_, ?_⟩
  · rw [a]; norm_num
  · rw [b]; norm_num
  · rw [c]; norm_num

end RH.LightVortex

end

#print axioms RH.LightVortex.gold_hop
#print axioms RH.LightVortex.gold_hops
#print axioms RH.LightVortex.electron_is_a_wave
#print axioms RH.LightVortex.one_step
#print axioms RH.LightVortex.ring_of_holes
#print axioms RH.LightVortex.vacuum_closes
#print axioms RH.LightVortex.leptons_miss
