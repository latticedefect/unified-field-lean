import Vendor.Whole.Dec31.ThesisCh7.BraidKernel
import Vendor.Whole.Dec31.ThesisCh4.SmallClosures
import Vendor.Whole.Dec26.HalfTurns.HalfTurns

/-!
# A braid that space does not see is a number of full twists, and the spinor sees whether that number is odd

Three strands that are braided give a matrix of `SL₂(ℤ)` (`RH.ThesisCh7.Braid.toSL2`), and a matrix of `SL₂` acts twice: on a spinor by itself, and on the events of space-time by `X ↦ A X A†` (`RH.PenroseSky.move`).

* **`moves_nothing_iff`**: a matrix of determinant 1 moves no event exactly if it is `1` or `−1`. So a spin matrix is known from what it does to space, up to its sign.
* **`braid_moves_nothing_iff`**: a braid of three strands moves no event exactly if it is in the centre of the braid group, and (`braid_moves_nothing_iff_twist`) exactly if it is a number of full twists.
* **`full_twist_sign`**: the full twist, done `k` times, moves no event and multiplies every spinor by `(−1)^k`. `same_twist`: it is the full twist `Δ²` of chapter 4 as well, `RH.ThesisCh4.SmallClosures.full_twist_to_SL2`.

**The chain, §3.0.7**: "At 360°, ψ = −1. … Only at 720° does ψ = +1", with "π₁(SO(3)) = Z₂". Here that is a statement about braids: one full twist is back for space and not for the spinor, and two are back for both.

**A correction of the work list** (`dag/plans/2027-01-01_derivation_chain_work_list.md`, line 311: "Missing: ker(SU(2) → SO(3)) = {±1}"). It is in the tree: `SO3Lift.lean` of ym_gap has the map `ad` of `SU(2)` onto `SO(3)` (`ad_surjective`) with the kernel `±1` (`ad_eq_one_iff`, `mem_ker_ad`). The sign of a round is there too: `RH.LightVortex.winding_sign` (`w` turns give `(−1)^w`) and `one_round_flips`; and who needs it: `RH.LightVortex.sign_forced_iff`, `electron_forced`, where the sign is forced for the electron's 428 cells and not for light's 429. None of these is imported here. New here are the kernel for the whole group of the sky, boosts included, and the braid.

**What it teaches.** Space forgets exactly the full twists, and the spinor keeps one bit of them, odd or even.

**What it is not.** The braids come in through `SL₂(ℤ)`, whose matrices also boost, so this is the group of Penrose's sky and not that of the turns alone. Nothing is said about belts, tethers, or `π₁`.

**Triviality check.** `moves_nothing_iff` is that a matrix which commutes with every matrix is a number. The depth of `braid_moves_nothing_iff` is in `RH.ThesisCh7.BraidKernel.kernel_iff_centre`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.BraidSpinor

open Matrix RH.PenroseSky RH.ThesisCh7.Braid RH.ThesisCh7.BraidKernel

/-- **A matrix of determinant 1 moves no event exactly if it is `1` or `−1`.** -/
theorem moves_nothing_iff {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 1) : (∀ X, move A X = X) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    have h1 : A * Aᴴ = 1 := by simpa [move] using h 1
    have h2 : Aᴴ * A = 1 := mul_eq_one_comm.1 h1
    have hc : ∀ X, A * X = X * A := fun X => by
      have := congrArg (· * A) (h X)
      simpa only [move, Matrix.mul_assoc, h2, Matrix.mul_one] using this
    have a := hc !![0, 1; 0, 0]
    have b := hc !![0, 0; 1, 0]
    have a0 := congrFun (congrFun a 0) 1
    have a1 := congrFun (congrFun a 1) 1
    have b1 := congrFun (congrFun b 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at a0 a1 b1
    have d : A 0 0 * A 0 0 = 1 := by rw [det_fin_two, a1, b1, ← a0] at hA; linear_combination hA
    rcases mul_self_eq_one_iff.1 d with e | e
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [e, a1, b1, ← a0]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [e, a1, b1, ← a0]
  · rintro (rfl | rfl) X <;> simp [move]

/-- What a braid does to a spinor: its matrix in `SL₂(ℤ)`, over `ℂ`. -/
def spin (g : B3) : Matrix (Fin 2) (Fin 2) ℂ := (Φ g).map (Int.castRingHom ℂ)

theorem spin_mul (g h : B3) : spin (g * h) = spin g * spin h := by rw [spin, Φ_mul, Matrix.map_mul]; rfl

theorem spin_det (g : B3) : (spin g).det = 1 := by
  have h : (Φ g).det = 1 := (toSL2 g).2
  have e := RingHom.map_det (Int.castRingHom ℂ) (Φ g)
  rw [h, map_one] at e
  exact e.symm

theorem spin_inj {g : B3} {M : Matrix (Fin 2) (Fin 2) ℤ} : spin g = M.map (Int.castRingHom ℂ) ↔ Φ g = M := by
  refine ⟨fun h => ?_, fun h => by rw [spin, h]⟩
  ext i j
  have := congrFun (congrFun h i) j
  simpa [spin] using this

/-- **A braid of three strands moves no event exactly if it is in the centre of the braid group.** -/
theorem braid_moves_nothing_iff (g : B3) : (∀ X, move (spin g) X = X) ↔ g ∈ Subgroup.center B3 := by
  have e1 : spin g = 1 ↔ Φ g = 1 := by
    rw [← spin_inj, Matrix.map_one _ (map_zero _) (map_one _)]
  have e2 : spin g = -1 ↔ Φ g = -1 := by
    rw [← spin_inj, show ((-1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ)) = -1 by ext i j; fin_cases i <;> fin_cases j <;> simp]
  rw [moves_nothing_iff (spin_det g), e1, e2, kernel_iff_centre]

/-- **A braid moves no event exactly if it is a number of full twists.** -/
theorem braid_moves_nothing_iff_twist (g : B3) : (∀ X, move (spin g) X = X) ↔ ∃ k : ℤ, g = c ^ k := by
  rw [braid_moves_nothing_iff, centre_iff]

theorem spin_twist : spin c = -1 := by
  rw [spin, Φ_c]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem spin_twists (k : ℤ) : spin (c ^ k) = ((-1 : ℂ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have one : spin 1 = 1 := by rw [spin, Φ_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have n : ∀ n : ℕ, spin (c ^ n) = ((-1 : ℂ) ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun n => by
    induction n with
    | zero => rw [pow_zero, one, pow_zero, one_smul]
    | succ n ih => rw [pow_succ, spin_mul, ih, spin_twist, pow_succ, mul_neg, mul_one, mul_neg_one, neg_smul]
  obtain ⟨n', rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast]; exact n n'
  · have h : spin (c ^ (-(n' : ℤ))) * spin (c ^ n') = 1 := by rw [← spin_mul, _root_.zpow_neg, zpow_natCast, inv_mul_cancel, one]
    have s : ((-1 : ℂ) ^ n') * (-1) ^ n' = 1 := by rw [← mul_pow]; simp
    rw [n, Matrix.mul_smul, Matrix.mul_one] at h
    have t : (-1 : ℂ) ^ (-(n' : ℤ)) = (-1) ^ n' := by rw [_root_.zpow_neg, zpow_natCast, inv_eq_of_mul_eq_one_left s]
    rw [t, ← h, smul_smul, s, one_smul]

/-- **The full twist, done `k` times, moves no event and multiplies every spinor by `(−1)^k`.** -/
theorem full_twist_sign (k : ℤ) : (∀ X, move (spin (c ^ k)) X = X) ∧ ∀ v : Fin 2 → ℂ, spin (c ^ k) *ᵥ v = ((-1 : ℂ) ^ k) • v :=
  ⟨(braid_moves_nothing_iff_twist _).2 ⟨k, rfl⟩, fun v => by rw [spin_twists, smul_mulVec, one_mulVec]⟩

/-- Chapter 4's full twist `Δ²` has the same matrix. -/
theorem same_twist : spin c = ((RH.ThesisCh4.SmallClosures.rep (RH.ThesisCh4.SmallClosures.Δ ^ 2) : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ) := by
  rw [RH.ThesisCh4.SmallClosures.full_twist_to_SL2, spin, Φ_c]

end RH.NightQuantum.BraidSpinor

#print axioms RH.NightQuantum.BraidSpinor.moves_nothing_iff
#print axioms RH.NightQuantum.BraidSpinor.braid_moves_nothing_iff
#print axioms RH.NightQuantum.BraidSpinor.braid_moves_nothing_iff_twist
#print axioms RH.NightQuantum.BraidSpinor.full_twist_sign
#print axioms RH.NightQuantum.BraidSpinor.same_twist
