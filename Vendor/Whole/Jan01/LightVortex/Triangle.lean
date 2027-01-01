import Vendor.Whole.Jan01.LightVortex.Racket

/-!
# The triangle that spins, and the one half

Tom, 2027-01-01: "its just the triangles spinning around", "all this is spinning little myers perry blackholes which are triangles", "its just a bunch of them", "and the .5 is the line".

**What the tree had**, used by name: a third of a turn about the time axis `[111]` carries each colour to the next (`RH.TurnHand.third_turn`, with the jitterbug's `cyc` in `RH.FamilyCoupling`, and triality in `RH.LightRung`'s `turn_is_triality`), and the mass of a pair is the rate of that turning (`RH.TurnHand.mass_is_rate`); the spin matrix of a scale and a turn (`RH.PenroseSky.boost`).

**1. One triangle, six steps.** **`triangle_six`**: turn the triangle of the three colours by a third of a turn, and do it again. After three steps the colours and space are back, and the spinor has the sign `−1`; after six the spinor is back too, and not before. So colour, which counts modulo three, and the twist, which counts modulo two, are one count modulo six, of one triangle that spins.

**2. Three planes of spin.** **`planes_turn_iff`**: let the three planes turn at the rates `Ω₁, Ω₂, Ω₃`. The turning of the planes into one another, the triangle's, goes together with that motion exactly if the three rates are equal. This is the hole of eight dimensions with equal spins, the thesis's cell.

**3. Many of them.** **`many_triangles`**: on the crystal, where every place turns the colours at one rate `Ω`, light that hops from place to place obeys Dirac's equation with the mass `Ω` (`RH.TurnHand.rate_dirac`; the sum over all its paths is `RH.TurnCost.many_steps`). The mass belongs to the lattice of them, and is how fast they turn.

**4. The one half.** **`one_half`**: the spin matrix halves what it is given. Of a prime's scale `log p` it makes `p^{1/2}`, and `|p^s|` is that number exactly on the line `Re s = ½`; of one whole turn `2π` it makes `e^{iπ} = −1`, the sign of the Möbius loop. **`own_mirror`**: in both the half is the one number that is its own mirror under `x ↦ 1 − x`: of `s` and `1 − s`, and of a twist and the same twist gone round the other way.

**What it teaches.** The half of the spin and the half of the line are the half in the spin matrix, once for a turn and once for a stretch.

**What does not come out.** The rate `Ω`: a hole at the greatest spin with one quantum turns at half of Planck's mass (`RH.TurnHand.node_mass`), some `10²²` times the electron's. One hole's rate is the wrong thing to compare: the electron is a wave of the whole lattice, 107 golden hops long (`Wave.lean`). That the holes of a lattice do pass the colours on at their own rate is put in. The Riemann hypothesis: that the zeros are on the line is a theorem of its own (`RH.riemann_hypothesis`), and not a consequence of this. That a Myers–Perry hole is a triangle is a reading: it has three planes, and the triangle is the three of them. An equal-sided triangle has two equal moments and does not flip as a racket does; nor does such a hole, which is round in each plane (`RH.SpinningTop.hole_is_round`). That the metric of the hole keeps the turning of part 2 is known for equal spins and is not proved here: what is proved is about the rates.

**Triviality check.** `triangle_six` is that `e^{iπ/3}` has the order six. `one_half` is `e^{z/2}` at two places. The content is that they are one matrix, the one that Frobenius is (`curve_moves`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Real RH.PenroseSky

/-- The spin matrix of a third of a turn. -/
def thirdSpin : Matrix (Fin 2) (Fin 2) ℂ := boost (Complex.I * (2 * π / 3 : ℝ))

theorem thirdSpin_pow (n : ℕ) : thirdSpin ^ n = boost (Complex.I * (n * (2 * π / 3) : ℝ)) := by
  induction n with
  | zero => rw [pow_zero]; simp [boost_zero]
  | succ n ih => rw [pow_succ, ih, thirdSpin, boost_mul]; congr 1; push_cast; ring

/-- **One triangle, six steps.** -/
theorem triangle_six : RH.TurnHand.carry ^ 3 = 1 ∧ (∀ X, move (thirdSpin ^ 3) X = X) ∧ thirdSpin ^ 3 = -1 ∧ thirdSpin ^ 6 = 1 ∧ ∀ n : ℕ, thirdSpin ^ n = 1 ↔ 6 ∣ n := by
  have h3 : thirdSpin ^ 3 = -1 := by
    have h := winding_sign 1
    rw [thirdSpin_pow, show (((3 : ℕ) : ℝ) * (2 * π / 3)) = 2 * π * ((1 : ℤ) : ℝ) by push_cast; ring, h]; simp
  have h6 : thirdSpin ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3, sq, neg_mul_neg, one_mul]
  refine ⟨?_, fun X => by rw [h3, move]; simp, h3, h6, fun n => ⟨fun h => ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [RH.TurnHand.carry, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  · have e := congrFun (congrFun h 0) 0
    rw [thirdSpin_pow, boost] at e
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val', Matrix.one_apply_eq] at e
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 e
    have a : ((n * (π / 3) : ℝ) : ℂ) * Complex.I = ((m * (2 * π) : ℝ) : ℂ) * Complex.I := by
      have : ((n * (π / 3) : ℝ) : ℂ) * Complex.I = Complex.I * ((n * (2 * π / 3) : ℝ) : ℂ) / 2 := by push_cast; ring
      rw [this, hm]; push_cast; ring
    have b : (n : ℝ) * (π / 3) = m * (2 * π) := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero a
    have c : (n : ℝ) = 6 * m := by have := pi_ne_zero; field_simp at b; linarith
    have d : (n : ℤ) = 6 * m := by exact_mod_cast c
    omega
  · rintro ⟨m, rfl⟩; rw [pow_mul, h6, one_pow]

/-- **Three planes that turn into one another**: the triangle's turning goes together with the turning of the planes at the rates `Ω` exactly if the three rates are equal. -/
theorem planes_turn_iff (Ω : Fin 3 → ℂ) : Matrix.diagonal Ω * RH.TurnHand.spinL = RH.TurnHand.spinL * Matrix.diagonal Ω ↔ Ω 0 = Ω 1 ∧ Ω 1 = Ω 2 := by
  have m0 : RH.TurnHand.muL ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [RH.TurnHand.muL] at this
  constructor
  · intro h
    have a := congrFun (congrFun h 0) 1
    have b := congrFun (congrFun h 1) 2
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at a b
    have s1 : RH.TurnHand.spinL 0 1 = RH.TurnHand.muL := by simp [RH.TurnHand.spinL, RH.TurnCost.turn]
    have s2 : RH.TurnHand.spinL 1 2 = RH.TurnHand.muL := by simp [RH.TurnHand.spinL, RH.TurnCost.turn]
    rw [s1] at a; rw [s2] at b
    exact ⟨mul_right_cancel₀ m0 (by rw [a]; ring), mul_right_cancel₀ m0 (by rw [b]; ring)⟩
  · rintro ⟨h1, h2⟩
    have e : ∀ i, Ω i = Ω 2 := by intro i; fin_cases i <;> simp [h1, h2]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, e i, e j, mul_comm]

/-- **A whole lattice of them is matter**: light that hops on the crystal, where every place turns the three colours at the rate `Ω`, has the energy of its hops and `Ω` times the turning of the triangle; and its pair of waves obeys Dirac's equation with the mass `Ω`, at every momentum. -/
theorem many_triangles (κ : Fin 3 → ℝ) (Ω : ℝ) : RH.TurnCost.energy κ (RH.TurnHand.muOf 0 Ω) = Matrix.diagonal (fun c => (κ c : ℂ)) + (Ω : ℂ) • RH.TurnHand.spinL ∧ (RH.TurnCost.pair κ (RH.TurnHand.muOf 0 Ω)) ^ 2 = ((Ω ^ 2 + ‖RH.TurnCost.mom κ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  constructor
  · have h3 : √3 * (Ω / √3) = Ω := mul_div_cancel₀ _ (by positivity)
    have h := RH.TurnHand.every_turn (RH.TurnHand.muOf 0 Ω)
    have z : RH.TurnCost.turn ((((RH.TurnHand.muOf 0 Ω).re : ℝ) : ℂ)) = 0 := by ext i j; simp [RH.TurnHand.muOf, RH.TurnCost.turn]
    have w : -(√3 * (RH.TurnHand.muOf 0 Ω).im) = Ω := by simp only [RH.TurnHand.muOf]; linarith
    rw [z, zero_add, w] at h
    rw [RH.TurnCost.energy, h]
  · have h := RH.TurnHand.rate_dirac κ 0 Ω
    rwa [Complex.ofReal_zero, zero_smul, add_zero] at h

/-- **The one half**: of a prime's scale the spin matrix makes `p^{1/2}`, the size that `p^s` has exactly on the line `Re s = ½`; of a whole turn it makes `−1`. -/
theorem one_half {p : ℕ} (hp : 1 < p) : (∀ z, boost z 0 0 = Complex.exp (z / 2)) ∧ (∀ s : ℂ, ‖(p : ℂ) ^ s‖ = ‖boost (Real.log p : ℝ) 0 0‖ ↔ s.re = 1 / 2) ∧ boost (Complex.I * (2 * π : ℝ)) 0 0 = -1 := by
  have h : ∀ z, boost z 0 0 = Complex.exp (z / 2) := fun z => by simp [boost]
  have p0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp
  refine ⟨h, fun s => ?_, ?_⟩
  · have e : ‖boost (Real.log p : ℝ) 0 0‖ = (p : ℝ) ^ (1 / 2 : ℝ) := by
      have r : (((Real.log p : ℝ) : ℂ) / 2).re = Real.log p * (1 / 2) := by
        rw [show ((Real.log p : ℝ) : ℂ) / 2 = ((Real.log p * (1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      rw [h, Complex.norm_exp, rpow_def_of_pos p0, r]
    rw [e, Complex.norm_natCast_cpow_of_pos (by omega)]
    exact ⟨fun g => le_antisymm ((rpow_le_rpow_left_iff p1).1 g.le) ((rpow_le_rpow_left_iff p1).1 g.ge), fun g => by rw [g]⟩
  · rw [h, show Complex.I * ((2 * π : ℝ) : ℂ) / 2 = π * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

/-- **The half is its own mirror, and nothing else is**: of `s` and `1 − s`; and a twist that is not a whole turn is the same gone round either way exactly if it is half a turn, up to whole turns. -/
theorem own_mirror : (∀ σ : ℝ, σ = 1 - σ ↔ σ = 1 / 2) ∧ ∀ δ : ℝ, (¬ ∃ j : ℤ, δ = j) → ((∃ j : ℤ, δ = -δ + j) ↔ ∃ j : ℤ, δ = 1 / 2 + j) := by
  refine ⟨fun σ => ⟨fun h => by linarith, fun h => by linarith⟩, fun δ hδ => ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj⟩
    rcases Int.even_or_odd' j with ⟨m, rfl | rfl⟩
    · exact absurd ⟨m, by push_cast at hj; linarith⟩ hδ
    · exact ⟨m, by push_cast at hj; linarith⟩
  · rintro ⟨j, hj⟩
    exact ⟨2 * j + 1, by push_cast; linarith⟩

end RH.LightVortex

end

#print axioms RH.LightVortex.triangle_six
#print axioms RH.LightVortex.planes_turn_iff
#print axioms RH.LightVortex.many_triangles
#print axioms RH.LightVortex.one_half
#print axioms RH.LightVortex.own_mirror
