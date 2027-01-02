import Vendor.Whole.Jan02.DiracBelt.Belt
import Vendor.Whole.Jan02.NightQuantum.BraidSpinor
import Vendor.Whole.Jan01.LightVortex.EnergySpin
import Vendor.Whole.Dec25.HiggsTorus.TurnedPeriod

/-!
# Where the belt is in the tree: one parity, five times

Tom, 2027-01-02: "its seems like we have feilds spinning in each other all the time, is this just the dirac belt trick everywehren".

`belt_iff` says that `n` full turns can be undone exactly if `n` is even. Here `Undone n` is put beside what the tree already had about a sign `−1`, each used by name.

* **`cover_moves`**: the turns are those of Penrose's picture of space-time (`RH.PenroseSky.move`), and `spinZ_boost`: the spin matrix is the tree's `boost (iθ)`.
* **`trick_is_crossover`**: the half-turn that undoes the double turn is the tree's crossover `w ↦ −1/w` (`RH.HalfTurns.crossM`), the one that exchanges the two horizons and the electron's two phases.
* **`undone_iff_spinor`**: the belt can be undone exactly if the spinor is back.
* **`undone_iff_braid`**: and exactly if the full twist of three strands, done `n` times, gives every spinor back (`RH.NightQuantum.BraidSpinor`).
* **`undone_iff_still`**: and exactly if light on a loop with the twist `n/2` has a wave without energy (`RH.LightVortex.still_wave_iff`).
* **`undone_iff_light`**: and exactly if `n` waves of the Möbius loop close together as light (`RH.LightVortex.never_alone`).
* **`held_costs`**: on a ring of `L` steps a spinor field that comes home turned `n` times, where the belt cannot be undone, has steps of at least `4/L²` times its size (`RH.HiggsTorus.turned_poincare`); and **`undone_iff_rest`**: a field other than nought can be at rest there exactly
  if the belt can be undone.

**What it teaches.** The mass of the Möbius loop, the price of a twisted ring and the sign of the braid are one thing: a turn that cannot be undone. A field that carries it has no state of rest.

**What does not come out.** That the electron's loop holds one turn: that is put in, as in `Mobius.lean`. Colour: a body without a symmetry gives no thirds (`no_third` in `Loops.lean`); one with a threefold symmetry does (`Bodies.lean`). A mass gap: `4/L²` falls with the ring.

**Triviality check.** Each join is one parity read twice. The content is `belt_iff`: that this parity is that of the turns which can be undone.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracBelt

open Matrix RH.PenroseSky

/-- The belt with `n` full turns can be undone with its ends held. -/
def Undone (n : ℤ) : Prop := (turns n).Homotopic (Path.refl 1)

theorem undone_iff (n : ℤ) : Undone n ↔ Even n := belt_iff n

/-! ## 1. The turns of space-time -/

/-- **It is the turn that the matrix gives the events of space-time**; the time is kept. -/
theorem cover_moves (A : SU2) (t : ℝ) (v : Fin 3 → ℝ) :
    move A.1 (event t (v 0) (v 1) (v 2)) = event t (((cover A).1 *ᵥ v) 0) (((cover A).1 *ᵥ v) 1) (((cover A).1 *ᵥ v) 2) := by
  have h := su2_unit A
  obtain ⟨h1, h2⟩ := su2_row A
  have e : A.1 = !![A.1 0 0, A.1 0 1; -star (A.1 0 1), star (A.1 0 0)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2]
  rw [cover_val, turnOf, e]
  generalize A.1 0 0 = a at h ⊢
  generalize A.1 0 1 = b at h ⊢
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only at h
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [move, event, rot, pow_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.conjTranspose_apply] <;>
    first | ring1 | linear_combination t * h

/-- The spin matrix of a turn is the tree's `boost`, at an imaginary speed. -/
theorem spinZ_boost (θ : ℝ) : (spinZ θ).1 = boost (Complex.I * θ) := by
  have e : Complex.exp (Complex.I * θ / 2) = ⟨Real.cos (θ / 2), Real.sin (θ / 2)⟩ := by
    rw [show Complex.I * (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · exact Complex.exp_ofReal_mul_I_re _
    · exact Complex.exp_ofReal_mul_I_im _
  have f : Complex.exp (-(Complex.I * θ / 2)) = ⟨Real.cos (θ / 2), -Real.sin (θ / 2)⟩ := by
    rw [show -(Complex.I * (θ : ℂ) / 2) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  rw [boost, e, f]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [spinZ, suOf]

/-- **The half-turn that undoes the double turn is the crossover** `w ↦ −1/w`. -/
theorem trick_is_crossover : (spinY Real.pi).1 = RH.HalfTurns.crossM := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [spinY, suOf, RH.HalfTurns.crossM]

/-! ## 2. One parity -/

theorem sign_iff (n : ℤ) : (-1 : ℂ) ^ n = 1 ↔ Even n := by
  constructor
  · intro h
    by_contra hn
    rw [(Int.not_even_iff_odd.1 hn).neg_one_zpow] at h
    norm_num at h
  · exact fun h => h.neg_one_zpow

theorem smul_one_iff (z : ℂ) : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 ↔ z = 1 :=
  ⟨fun h => by simpa using congrFun (congrFun h 0) 0, fun h => by rw [h, one_smul]⟩

/-- **The belt can be undone exactly if the spinor is back.** -/
theorem undone_iff_spinor (n : ℤ) : Undone n ↔ boost (Complex.I * (2 * Real.pi * n : ℝ)) = 1 := by
  rw [undone_iff, RH.LightVortex.winding_sign, smul_one_iff, sign_iff]

/-- **And exactly if `n` full twists of three strands give the spinor back.** -/
theorem undone_iff_braid (n : ℤ) : Undone n ↔ RH.NightQuantum.BraidSpinor.spin (RH.ThesisCh7.BraidKernel.c ^ n) = 1 := by
  rw [undone_iff, RH.NightQuantum.BraidSpinor.spin_twists, smul_one_iff, sign_iff]

/-- **And exactly if light on a loop with half so many turns of twist has a wave without energy.** -/
theorem undone_iff_still (R : ℝ) (n : ℤ) : Undone n ↔ RH.LightVortex.Closes R (n / 2) 0 := by
  rw [undone_iff, RH.LightVortex.still_wave_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
  · rintro ⟨j, h⟩; exact ⟨j, by
      have h2 : (n : ℝ) = j + j := by linarith
      exact_mod_cast h2⟩

/-- **And exactly if `n` waves of the Möbius loop close together as light.** -/
theorem undone_iff_light {R : ℝ} {n : ℕ} (k : Fin n → ℝ) (h : ∀ i, RH.LightVortex.Closes R (1 / 2) (k i)) : Undone n ↔ RH.LightVortex.Closes R 0 (∑ i, k i) := by
  rw [undone_iff, RH.LightVortex.never_alone k h, Int.even_coe_nat]

/-! ## 3. What it costs -/

theorem spinor_round (n : ℤ) (v : Fin 2 → ℂ) : boost (Complex.I * (2 * Real.pi * n : ℝ)) *ᵥ v = (-1 : ℂ) ^ n • v := by
  rw [RH.LightVortex.winding_sign, smul_mulVec]; congr 1; convert Matrix.one_mulVec v

/-- **A spinor field can be at rest on a ring with `n` turns in it exactly if the belt can be undone.** -/
theorem undone_iff_rest (n : ℤ) : Undone n ↔ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ boost (Complex.I * (2 * Real.pi * n : ℝ)) *ᵥ v = v := by
  rw [undone_iff, ← sign_iff]
  constructor
  · exact fun h => ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), by rw [spinor_round, h, one_smul]⟩
  · rintro ⟨v, hv, h⟩
    rw [spinor_round] at h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact mul_right_cancel₀ hi ((congrFun h i).trans (one_mul _).symm)

/-- **What cannot be undone costs energy.** A spinor field on a ring of `L` steps that comes home turned `n` times, where the belt cannot be undone: the squares of its steps add up to at least `4/L²` times its size. -/
theorem held_costs {n : ℤ} (hn : ¬ Undone n) {L : ℕ} {X : ℕ → EuclideanSpace ℂ (Fin 2)}
    (hX : ∀ j, X (j + L) = WithLp.toLp 2 (boost (Complex.I * (2 * Real.pi * n : ℝ)) *ᵥ (X j).ofLp)) :
    4 * ∑ j ∈ Finset.range L, ‖X j‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, ‖X (j + 1) - X j‖ ^ 2 := by
  have o : (-1 : ℂ) ^ n = -1 := (Int.not_even_iff_odd.1 fun h => hn ((undone_iff n).2 h)).neg_one_zpow
  have h' : ∀ j, X (j + L) = -X j := fun j => by
    rw [hX, spinor_round, o, neg_one_smul]; rfl
  have t := RH.HiggsTorus.turned_poincare (R := fun u : EuclideanSpace ℂ (Fin 2) => -u) (fun u v => by rw [neg_sub_neg, norm_sub_rev]) h'
  refine le_trans (le_of_eq ?_) t
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -X j - X j = -((2 : ℝ) • X j) by rw [two_smul]; abel, norm_neg, norm_smul]
  norm_num; ring

end RH.DiracBelt

#print axioms RH.DiracBelt.cover_moves
#print axioms RH.DiracBelt.trick_is_crossover
#print axioms RH.DiracBelt.undone_iff_spinor
#print axioms RH.DiracBelt.undone_iff_braid
#print axioms RH.DiracBelt.undone_iff_still
#print axioms RH.DiracBelt.undone_iff_light
#print axioms RH.DiracBelt.undone_iff_rest
#print axioms RH.DiracBelt.held_costs
