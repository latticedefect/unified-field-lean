import Vendor.Whole.Dec30.ShannonGravity.OneFlip
import Vendor.Whole.Dec25.RootIILimit.ConeClassic
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.Cycle

/-!
# How the flip travels: each cell swings from one horizon to the other and the next cell does the same a moment later

Tom, 2026-12-30: "like do you undrestand this si the definity and how energy travels", "whay its h/2"; 2026-12-31: "Yes, travel".

A ring of `N = n + 1` cells, joined by springs, with the flip `z ↦ −1/z` in one link (`flipAt`).

* **`handed_on`**: moving the flip to the next link costs nothing. The springs do not see where on the ring it is, only that it is there; what changes is the cell it passes, whose shape goes to its flip, one horizon to the other.
* **The motion.** `RingMotion`: the tree's equations of motion of the lattice (`IsLatticeWaveMap`) with links, at a stiffness `K(t)`. `tree_motion`: without a flip and with the clock of the Gowdy metrics it is the tree's. On the line of the two horizons, `z = i e^φ`, the flip is `φ ↦ −φ` (`flip_vert`), so a
  ring with the flip closes with a sign, `φ(j + N) = −φ(j)`, and **`motion_of_sign`**: every solution of the plain spring equation that closes with a sign is a motion of the ring, with nothing left out.
* **`flip_travels`**: the wave `φ = A cos(q j − ω t)`, `q = (2k + 1)π/N`, `ω = 2c sin(q/2)`, at the stiffness `c²`, is such a motion, and
  1. **it is handed on**: what the cell `j` does at the time `t` the next does at `t + q/ω`, and past the link with the flip it does its flip;
  2. **its energy is handed on** with it, whole;
  3. in the time `π/ω` every cell is flipped, and in twice that it is back;
  4. every cell swings between the two horizons of the hole of mass `a cosh A` and spin `a`, whose flip holds `(2A)²/N` at rest (`held_boost`).
* **`speed_le`**, **`speed_of_light`**: it passes at most `c` cells in a unit of time, and just `c`, the speed of light on the ring, as the cells become many.
* **`energy_is_flip_rate`**: one quantum of the wave, `ω` where `ħ = 1`, is `h/2` times the number of flips of a cell in a unit of time, exactly, on every ring. **`half_quantum`**: and the quantum times the time light takes to go round tends to `(2k + 1) h/2`: odd multiples of `h/2`, because the wave has to
  go round twice to come back.
* **`cannot_stand`**: a ring with the flip can be at rest only with every cell at `i`, the closed hole (on the line of the horizons; the tree's `antiperiodic_poincare`, there for the gluons `W±`, which close with the same sign).

**What it teaches.** Energy travels by the flip being handed on. It is `h/2` and not `h` because one round of the ring turns a shape into its flip and only two bring it back. This ties the `h/2` of a phase (`flip_is_half_h`) to the
energy of a flip that moves on a ring of springs. The energy a flip holds at rest, `held M a / N`, is a classical number and stays a separate one: it sets how far the cells swing, not how fast.

**`one_flip_moves`**: `RH.OneFlip.one_flip` with the travel added, 19 clauses, no hypothesis.

**Used by name.** `couplingLink_gauge`, `gx_vert`, `gy_vert`, `cc_vert`, `S_iy`, `S_generator`, `antiperiodic_poincare`, `held_boost`, Mathlib's `Real.sinc`.

**Triviality check.** On the line of the horizons the equations are those of plain springs, and the wave is the usual one. New are the sign, which is the flip, and what follows from it: the half waves. That a quantum of a wave of frequency `ω` has the energy `ħω` is a reading in `energy_is_flip_rate`; it is proved for this ring in `QuantumFlip.lean` (`whole_flips`), from the commutator.

What is not here: motion off the line of the horizons, so matter's wall, which a turn about `i` carries to this one, is not written; the quantum ring with this flip (it is in `QuantumFlip.lean` and `Hands.lean`); a pulse in place of a wave; the clock of a real universe, under which the stiffness runs.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.Travel

open UpperHalfPlane Finset Filter Topology
open RH.FrobeniusAxes (planckH)
open RH.BilliardBound (W wel wel_smul)
open RH.GravityLaw.UnfoldedLattice (couplingLink couplingLink_gauge)
open RH.GravityLaw.RootIILimit (gx gy gx_vert gy_vert vert vert_re vert_im cc_vert cc_coe IsLatticeWaveMap)
open RH.HoleComplexTime (HorizonPt)
open RH.HalphenFlow (iy)

/-! ## 1. The flip in a link, and moving it -/

/-- The flip as a relabelling. -/
def flipW : W := wel (RH.GravityLaw.BianchiNine.glZ ModularGroup.S)

theorem flipW_smul (z : ℍ) : flipW • z = ModularGroup.S • z := by rw [flipW, wel_smul, (RH.GravityLaw.WallCrossing.S_generator z).2.2.1]

theorem vert_eq (φ : ℝ) : vert φ = iy (Real.exp φ) (Real.exp_pos φ) := by
  apply UpperHalfPlane.ext
  show (⟨0, Real.exp φ⟩ : ℂ) = Complex.I * ((Real.exp φ : ℝ) : ℂ)
  generalize Real.exp φ = e
  apply Complex.ext <;> simp

/-- **On the line of the horizons the flip is a sign.** -/
theorem flip_vert (φ : ℝ) : flipW • vert φ = vert (-φ) := by
  rw [flipW_smul, vert_eq, vert_eq]
  exact RH.HoleComplexTime.S_iy _ _ (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

theorem flip_inv_vert (φ : ℝ) : flipW⁻¹ • vert φ = vert (-φ) := by rw [inv_smul_eq_iff, flip_vert, neg_neg]

theorem dist_vert (φ ψ : ℝ) : dist (vert φ) (vert ψ) = |φ - ψ| := by
  have h := cc_vert φ ψ
  rw [cc_coe] at h
  rw [← Real.arcosh_cosh dist_nonneg, h, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

variable {n : ℕ}

/-- The flip in the link `i`, nothing in the others. -/
def flipAt (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) → W := fun j => if j = i then flipW else 1

theorem rot_ne (hn : 1 ≤ n) (i : Fin (n + 1)) : finRotate (n + 1) i ≠ i := by
  rw [finRotate_apply]
  intro h
  have h1 : (1 : Fin (n + 1)) = 0 := by simpa using h
  rw [Fin.one_eq_zero_iff] at h1
  omega

/-- **The flip is handed to the next link for nothing**; the cell it passes goes to its flip. -/
theorem handed_on (hn : 1 ≤ n) (i : Fin (n + 1)) (y : Fin (n + 1) → ℍ) :
    couplingLink (flipAt n (finRotate (n + 1) i)) (fun j => if j = finRotate (n + 1) i then flipW • y j else y j) = couplingLink (flipAt n i) y := by
  set ρ := finRotate (n + 1) with hρ
  have hi := rot_ne hn i
  rw [← couplingLink_gauge (fun j => if j = ρ i then flipW else 1) (flipAt n i) y]
  congr 1
  · funext j
    simp only [flipAt, ← hρ, ρ.injective.eq_iff]
    by_cases h1 : j = i
    · subst h1; simp
    · by_cases h2 : j = ρ i
      · subst h2; simp [h1]
      · simp [h1, h2]
  · funext j
    by_cases h2 : j = ρ i
    · simp [h2]
    · simp [h2]

/-! ## 2. The motion of the ring -/

/-- **The motion of a ring with links**, at the stiffness `K`: the tree's `IsLatticeWaveMap` with its clock taken as `K` and a link between neighbours. `(a, b)` is the velocity in the frame `y ∂_x`, `y ∂_y`. -/
structure RingMotion (K : ℝ → ℝ) (ℓ : Fin (n + 1) → W) (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ) : Prop where
  dx : ∀ t j, HasDerivAt (fun t => (z t j).re) ((z t j).im * a t j) t
  dy : ∀ t j, HasDerivAt (fun t => (z t j).im) ((z t j).im * b t j) t
  da : ∀ t j, HasDerivAt (fun t => a t j) (a t j * b t j -
    K t / 2 * (gx (z t j) (ℓ j • z t (finRotate (n + 1) j)) + gx (z t j) ((ℓ ((finRotate (n + 1)).symm j))⁻¹ • z t ((finRotate (n + 1)).symm j)))) t
  db : ∀ t j, HasDerivAt (fun t => b t j) (-(a t j) ^ 2 -
    K t / 2 * (gy (z t j) (ℓ j • z t (finRotate (n + 1) j)) + gy (z t j) ((ℓ ((finRotate (n + 1)).symm j))⁻¹ • z t ((finRotate (n + 1)).symm j)))) t

/-- Without links, and with the clock of the Gowdy metrics, it is the tree's lattice wave map. -/
theorem tree_motion {L σ τ : ℝ} {z : ℝ → Fin (n + 1) → ℍ} {a b : ℝ → Fin (n + 1) → ℝ} (h : RingMotion (fun t => (((n : ℝ) + 1) / L * Real.exp (-t)) ^ 2) (fun _ => 1) z a b) : IsLatticeWaveMap L n σ τ z a b where
  dx t _ j := (h.dx t j).hasDerivWithinAt
  dy t _ j := (h.dy t j).hasDerivWithinAt
  da t _ j := (h.da t j).hasDerivWithinAt.congr_deriv (by simp only [inv_one, one_smul]; ring)
  db t _ j := (h.db t j).hasDerivWithinAt.congr_deriv (by simp only [inv_one, one_smul]; ring)

/-- The neighbour on the right, through its link, for a field that closes with a sign. -/
theorem right_eq {φ : ℤ → ℝ} (hs : ∀ m, φ (m + (n + 1 : ℕ)) = -φ m) (j : Fin (n + 1)) :
    flipAt n (Fin.last n) j • vert (φ ((finRotate (n + 1) j : ℕ) : ℤ)) = vert (φ (((j : ℕ) : ℤ) + 1)) := by
  by_cases h : j = Fin.last n
  · subst h
    have h1 := hs 0
    rw [flipAt, if_pos rfl, finRotate_last, flip_vert]
    congr 1
    rw [Fin.val_zero, Nat.cast_zero, ← h1, Fin.val_last]
    congr 1; push_cast; ring
  · rw [flipAt, if_neg h, one_smul, coe_finRotate_of_ne_last h]
    push_cast; rfl

/-- And on the left. -/
theorem left_eq {φ : ℤ → ℝ} (hs : ∀ m, φ (m + (n + 1 : ℕ)) = -φ m) (j : Fin (n + 1)) :
    (flipAt n (Fin.last n) ((finRotate (n + 1)).symm j))⁻¹ • vert (φ ((((finRotate (n + 1)).symm j : Fin (n + 1)) : ℕ) : ℤ)) = vert (φ (((j : ℕ) : ℤ) - 1)) := by
  obtain ⟨i, rfl⟩ := (finRotate (n + 1)).surjective j
  rw [Equiv.symm_apply_apply]
  by_cases h : i = Fin.last n
  · subst h
    have h1 := hs (-1)
    rw [flipAt, if_pos rfl, finRotate_last, flip_inv_vert]
    congr 1
    rw [Fin.val_zero, Nat.cast_zero, zero_sub, Fin.val_last, eq_comm, ← neg_eq_iff_eq_neg, ← h1]
    congr 1; push_cast; ring
  · rw [flipAt, if_neg h, inv_one, one_smul, coe_finRotate_of_ne_last h]
    congr 2; push_cast; ring

/-- **Every solution of the spring equation that closes with a sign is a motion of the ring with the flip.** -/
theorem motion_of_sign {K : ℝ → ℝ} {φ p : ℝ → ℤ → ℝ} (hs : ∀ t m, φ t (m + (n + 1 : ℕ)) = -φ t m) (h1 : ∀ t m, HasDerivAt (fun t => φ t m) (p t m) t)
    (h2 : ∀ t m, HasDerivAt (fun t => p t m) (K t * (φ t (m + 1) - 2 * φ t m + φ t (m - 1))) t) :
    RingMotion (n := n) K (flipAt n (Fin.last n)) (fun t j => vert (φ t ((j : ℕ) : ℤ))) (fun _ _ => 0) (fun t j => p t ((j : ℕ) : ℤ)) where
  dx t j := by simp only [vert_re, mul_zero]; exact hasDerivAt_const _ _
  dy t j := by simp only [vert_im]; exact (h1 t _).exp
  da t j := by
    simp only [right_eq (hs t), left_eq (hs t), gx_vert]
    exact (hasDerivAt_const _ _).congr_deriv (by ring)
  db t j := by
    simp only [right_eq (hs t), left_eq (hs t), gy_vert]
    exact (h2 t _).congr_deriv (by ring)

/-! ## 3. The travelling flip -/

variable {A c : ℝ} {k : ℕ}

/-- The turn of the wave from one cell to the next: `N` of them make an odd number of half turns. -/
def turn (n k : ℕ) : ℝ := (2 * k + 1) * Real.pi / (n + 1)

/-- Its frequency on springs of stiffness `c²`. -/
def freq (c : ℝ) (n k : ℕ) : ℝ := 2 * c * Real.sin (turn n k / 2)

/-- The wave. -/
def wave (A c : ℝ) (n k : ℕ) (t : ℝ) (m : ℤ) : ℝ := A * Real.cos (turn n k * m - freq c n k * t)

/-- Its velocity. -/
def waveV (A c : ℝ) (n k : ℕ) (t : ℝ) (m : ℤ) : ℝ := A * freq c n k * Real.sin (turn n k * m - freq c n k * t)

/-- The shapes of the cells. -/
def shapes (A c : ℝ) (n k : ℕ) (t : ℝ) (j : Fin (n + 1)) : ℍ := vert (wave A c n k t ((j : ℕ) : ℤ))

theorem turn_pos (n k : ℕ) : 0 < turn n k := by unfold turn; have := Real.pi_pos; positivity

theorem turn_round (n k : ℕ) : turn n k * (n + 1) = (2 * k + 1) * Real.pi := by unfold turn; field_simp

theorem half_turn_lt (hk : k ≤ n) : turn n k / 2 < Real.pi := by
  have hp := Real.pi_pos
  have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk
  rw [turn, div_div, div_lt_iff₀ (by positivity)]
  nlinarith

theorem freq_pos (hc : 0 < c) (hk : k ≤ n) : 0 < freq c n k := by
  have h := Real.sin_pos_of_pos_of_lt_pi (half_pos (turn_pos n k)) (half_turn_lt hk)
  unfold freq; positivity

theorem cos_odd (x : ℝ) (k : ℕ) : Real.cos (x + (2 * k + 1) * Real.pi) = -Real.cos x := by
  rw [show x + (2 * k + 1) * Real.pi = x + Real.pi + (k : ℤ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]

theorem sin_odd (x : ℝ) (k : ℕ) : Real.sin (x + (2 * k + 1) * Real.pi) = -Real.sin x := by
  rw [show x + (2 * k + 1) * Real.pi = x + Real.pi + (k : ℤ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]

/-- Once round the ring the wave has turned over. -/
theorem wave_sign (A c : ℝ) (n k : ℕ) (t : ℝ) (m : ℤ) : wave A c n k t (m + (n + 1 : ℕ)) = -wave A c n k t m := by
  have h := turn_round n k
  rw [wave, show turn n k * ((m + (n + 1 : ℕ) : ℤ) : ℝ) - freq c n k * t = turn n k * m - freq c n k * t + (2 * k + 1) * Real.pi by push_cast; linear_combination h, cos_odd, wave]
  ring

theorem waveV_sign (A c : ℝ) (n k : ℕ) (t : ℝ) (m : ℤ) : waveV A c n k t (m + (n + 1 : ℕ)) = -waveV A c n k t m := by
  have h := turn_round n k
  rw [waveV, show turn n k * ((m + (n + 1 : ℕ) : ℤ) : ℝ) - freq c n k * t = turn n k * m - freq c n k * t + (2 * k + 1) * Real.pi by push_cast; linear_combination h, sin_odd, waveV]
  ring

theorem wave_deriv (A c : ℝ) (n k : ℕ) (t : ℝ) (m : ℤ) : HasDerivAt (fun t => wave A c n k t m) (waveV A c n k t m) t := by
  have h : HasDerivAt (fun t : ℝ => turn n k * m - freq c n k * t) (-freq c n k) t := by simpa using ((hasDerivAt_id t).const_mul (freq c n k)).const_sub (turn n k * m)
  exact (h.cos.const_mul A).congr_deriv (by rw [waveV]; ring)

theorem waveV_deriv (A c : ℝ) (n k : ℕ) (t : ℝ) (m : ℤ) :
    HasDerivAt (fun t => waveV A c n k t m) (c ^ 2 * (wave A c n k t (m + 1) - 2 * wave A c n k t m + wave A c n k t (m - 1))) t := by
  have h : HasDerivAt (fun t : ℝ => turn n k * m - freq c n k * t) (-freq c n k) t := by simpa using ((hasDerivAt_id t).const_mul (freq c n k)).const_sub (turn n k * m)
  refine (h.sin.const_mul (A * freq c n k)).congr_deriv ?_
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = turn n k * m - freq c n k * t := ⟨_, rfl⟩
  have e1 : wave A c n k t (m + 1) = A * Real.cos (x + turn n k) := by rw [wave, hx]; congr 2; push_cast; ring
  have e2 : wave A c n k t (m - 1) = A * Real.cos (x - turn n k) := by rw [wave, hx]; congr 2; push_cast; ring
  have e3 : Real.cos (turn n k) = 1 - 2 * Real.sin (turn n k / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (turn n k / 2)
    have h2 := Real.sin_sq_add_cos_sq (turn n k / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero)] at h1
    linarith
  rw [e1, e2, wave, ← hx, Real.cos_add, Real.cos_sub, e3, show freq c n k = 2 * c * Real.sin (turn n k / 2) from rfl]
  ring

/-- The energy at a cell: its motion and the spring to the next. -/
def energyAt (c : ℝ) (ℓ : Fin (n + 1) → W) (z : ℝ → Fin (n + 1) → ℍ) (b : ℝ → Fin (n + 1) → ℝ) (t : ℝ) (j : Fin (n + 1)) : ℝ :=
  b t j ^ 2 + c ^ 2 * dist (z t j) (ℓ j • z t (finRotate (n + 1) j)) ^ 2

theorem wave_next (hc : 0 < c) (hk : k ≤ n) (t : ℝ) (m : ℤ) : wave A c n k (t + turn n k / freq c n k) (m + 1) = wave A c n k t m := by
  have h := (freq_pos hc hk).ne'
  rw [wave, wave]; congr 2; push_cast; field_simp; ring

theorem waveV_next (hc : 0 < c) (hk : k ≤ n) (t : ℝ) (m : ℤ) : waveV A c n k (t + turn n k / freq c n k) (m + 1) = waveV A c n k t m := by
  have h := (freq_pos hc hk).ne'
  rw [waveV, waveV]; congr 2; push_cast; field_simp; ring

/-- **The flip travels.** A motion of the ring with the flip in it, in which every cell does what the one before it did, `turn/freq` later. -/
theorem flip_travels (A : ℝ) (hc : 0 < c) (hk : k ≤ n) {a : ℝ} (ha : 0 < a) :
    RingMotion (n := n) (fun _ => c ^ 2) (flipAt n (Fin.last n)) (shapes A c n k) (fun _ _ => 0) (fun t j => waveV A c n k t ((j : ℕ) : ℤ)) ∧
      (∀ t j, shapes A c n k (t + turn n k / freq c n k) (finRotate (n + 1) j) = flipAt n (Fin.last n) j • shapes A c n k t j) ∧
      (∀ t j, energyAt c (flipAt n (Fin.last n)) (shapes A c n k) (fun t j => waveV A c n k t ((j : ℕ) : ℤ)) (t + turn n k / freq c n k) (finRotate (n + 1) j) =
        energyAt c (flipAt n (Fin.last n)) (shapes A c n k) (fun t j => waveV A c n k t ((j : ℕ) : ℤ)) t j) ∧
      (∀ t j, shapes A c n k (t + Real.pi / freq c n k) j = ModularGroup.S • shapes A c n k t j ∧ shapes A c n k (t + 2 * (Real.pi / freq c n k)) j = shapes A c n k t j) ∧
      HorizonPt (a * Real.cosh A) a (vert A) ∧ HorizonPt (a * Real.cosh A) a (vert (-A)) ∧ ∀ t m, |wave A c n k t m| ≤ |A| := by
  have hw := freq_pos hc hk
  have hz : ∀ (t : ℝ) (j : Fin (n + 1)), flipAt n (Fin.last n) j • shapes A c n k t (finRotate (n + 1) j) = vert (wave A c n k t (((j : ℕ) : ℤ) + 1)) := fun t j => right_eq (wave_sign A c n k t) j
  have hE : ∀ (t : ℝ) (j : Fin (n + 1)), energyAt c (flipAt n (Fin.last n)) (shapes A c n k) (fun t j => waveV A c n k t ((j : ℕ) : ℤ)) t j =
      waveV A c n k t ((j : ℕ) : ℤ) ^ 2 + c ^ 2 * (wave A c n k t ((j : ℕ) : ℤ) - wave A c n k t (((j : ℕ) : ℤ) + 1)) ^ 2 := fun t j => by
    rw [energyAt, hz, shapes, dist_vert, sq_abs]
  have hpt : ∀ x : ℝ, x = A ∨ x = -A → HorizonPt (a * Real.cosh A) a (vert x) := by
    intro x hx
    have hcosh : Real.cosh A = Real.cosh x := by rcases hx with rfl | rfl <;> simp
    have e0 : 2 * (a * Real.cosh A) / a = Real.exp x + Real.exp (-x) := by rw [hcosh, Real.cosh_eq]; field_simp
    have e1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    show ((⟨0, Real.exp x⟩ : ℂ)) ^ 2 - Complex.I * ((2 * (a * Real.cosh A) / a : ℝ) : ℂ) * ⟨0, Real.exp x⟩ - 1 = 0
    rw [e0]
    generalize Real.exp x = u at *
    generalize Real.exp (-x) = v at *
    apply Complex.ext
    · simp [pow_two]; linear_combination e1
    · simp [pow_two]
  refine ⟨motion_of_sign (wave_sign A c n k) (wave_deriv A c n k) (waveV_deriv A c n k), fun t j => ?_, fun t j => ?_, fun t j => ⟨?_, ?_⟩, hpt A (Or.inl rfl), hpt (-A) (Or.inr rfl), fun t m => ?_⟩
  · have h1 := hz (t + turn n k / freq c n k) j
    rw [wave_next hc hk] at h1
    by_cases h : j = Fin.last n
    · have h2 : flipAt n (Fin.last n) j = flipW := by rw [flipAt, if_pos h]
      rw [h2] at h1 ⊢
      rw [eq_inv_smul_iff.2 h1, flip_inv_vert, shapes, flip_vert]
    · have h2 : flipAt n (Fin.last n) j = 1 := by rw [flipAt, if_neg h]
      rw [h2, one_smul] at h1 ⊢
      exact h1
  · rw [hE, hE]
    by_cases h : j = Fin.last n
    · subst h
      have hv := waveV_sign A c n k (t + turn n k / freq c n k) 0
      have h0 := wave_sign A c n k (t + turn n k / freq c n k) 0
      have h1 := wave_sign A c n k (t + turn n k / freq c n k) 1
      have e0 : (0 : ℤ) + (n + 1 : ℕ) = (n : ℤ) + 1 := by push_cast; ring
      have e1 : (1 : ℤ) + (n + 1 : ℕ) = ((n : ℤ) + 1) + 1 := by push_cast; ring
      rw [e0, waveV_next hc hk] at hv
      rw [e0, wave_next hc hk] at h0
      rw [e1, wave_next hc hk] at h1
      rw [finRotate_last, Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_last, hv, h0, h1]
      ring
    · rw [coe_finRotate_of_ne_last h]
      push_cast
      rw [waveV_next hc hk, wave_next hc hk, wave_next hc hk]
  · rw [← flipW_smul, shapes, shapes, flip_vert, wave, wave, ← mul_neg, ← Real.cos_sub_pi]
    congr 3; field_simp; ring
  · rw [shapes, shapes, wave, wave, ← Real.cos_sub_two_pi (turn n k * _ - freq c n k * t)]
    congr 3; field_simp; ring
  · rw [wave, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one _)

/-- One round of the ring is an odd number of flips: one, for the longest wave. -/
theorem round_is_flips (hc : 0 < c) (hk : k ≤ n) : ((n : ℝ) + 1) * (turn n k / freq c n k) = (2 * k + 1) * (Real.pi / freq c n k) := by
  have h := (freq_pos hc hk).ne'
  have h1 := turn_round n k
  field_simp; linarith

/-! ## 4. Its speed and its energy -/

/-- **It passes at most `c` cells in a unit of time.** -/
theorem speed_le (hc : 0 < c) (n k : ℕ) : freq c n k / turn n k ≤ c := by
  have h := turn_pos n k
  rw [div_le_iff₀ h, freq]
  have h1 := Real.sin_le (half_pos h).le
  nlinarith

theorem half_turn_tendsto (k : ℕ) : Tendsto (fun n : ℕ => turn n k / 2) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2 * k + 1) * Real.pi / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((2 * k + 1) * Real.pi / 2 * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [turn]; field_simp

theorem sinc_tendsto (k : ℕ) : Tendsto (fun n : ℕ => Real.sinc (turn n k / 2)) atTop (𝓝 1) := by
  have h := (Real.continuous_sinc.tendsto 0).comp (half_turn_tendsto k)
  rwa [Real.sinc_zero] at h

theorem freq_sinc (c : ℝ) (n k : ℕ) : freq c n k = c * turn n k * Real.sinc (turn n k / 2) := by
  have h := (half_pos (turn_pos n k)).ne'
  have h' := (turn_pos n k).ne'
  rw [freq, Real.sinc_of_ne_zero h]; field_simp

/-- **As the cells become many it goes at the speed `c`, the speed of light on the ring.** -/
theorem speed_of_light (c : ℝ) (k : ℕ) : Tendsto (fun n : ℕ => freq c n k / turn n k) atTop (𝓝 c) := by
  have h := (sinc_tendsto k).const_mul c
  rw [mul_one] at h
  refine h.congr fun n => ?_
  have := (turn_pos n k).ne'
  rw [freq_sinc]; field_simp

/-- **One quantum of the travelling flip is `h/2` times the rate at which a cell is flipped** (`ħ = 1`; a cell is flipped once in the time `π/ω`). -/
theorem energy_is_flip_rate (hc : 0 < c) (hk : k ≤ n) : freq c n k = planckH / 2 * (1 / (Real.pi / freq c n k)) := by
  have h := (freq_pos hc hk).ne'
  have := Real.pi_pos.ne'
  unfold planckH; field_simp

/-- **The quantum times the time light takes to go round the ring tends to an odd number of `h/2`**, one for the longest wave. -/
theorem half_quantum (hc : 0 < c) (k : ℕ) : Tendsto (fun n : ℕ => freq c n k * (((n : ℝ) + 1) / c)) atTop (𝓝 ((2 * k + 1) * (planckH / 2))) := by
  have h := (sinc_tendsto k).const_mul ((2 * k + 1) * Real.pi)
  rw [mul_one] at h
  have e : (2 * (k : ℝ) + 1) * (planckH / 2) = (2 * k + 1) * Real.pi := by unfold planckH; ring
  rw [e]
  refine h.congr fun n => ?_
  have h1 := turn_round n k
  rw [freq_sinc, ← h1]; field_simp

/-! ## 5. It cannot stand still -/

/-- The springs of a ring with the flip, on the line of the horizons, are the tree's cycle that closes with a sign. -/
theorem coupling_sign (x : Fin (n + 1) → ℝ) : couplingLink (flipAt n (Fin.last n)) (fun j => vert (x j)) = YMCentre.Compactified.antiperiodicCycleEnergy (n + 1) (by omega) x := by
  rw [couplingLink, YMCentre.Compactified.antiperiodicCycleEnergy, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin n, dist (vert (x i.castSucc)) (flipAt n (Fin.last n) i.castSucc • vert (x (finRotate (n + 1) i.castSucc))) ^ 2 = (x i.succ - x i.castSucc) ^ 2 := fun i => by
    rw [flipAt, if_neg (Fin.castSucc_lt_last i).ne, one_smul, dist_vert, sq_abs, finRotate_apply, Fin.coeSucc_eq_succ]; ring
  have h2 : dist (vert (x (Fin.last n))) (flipAt n (Fin.last n) (Fin.last n) • vert (x (finRotate (n + 1) (Fin.last n)))) ^ 2 = (x 0 + x (Fin.last n)) ^ 2 := by
    rw [flipAt, if_pos rfl, finRotate_last, flip_vert, dist_vert, sq_abs]; ring
  rw [h2, Finset.sum_congr rfl fun i _ => h1 i]
  have h3 : ∀ i : Fin n, (if h : ((i.castSucc : Fin (n + 1)) : ℕ) + 1 < n + 1 then (x ⟨((i.castSucc : Fin (n + 1)) : ℕ) + 1, h⟩ - x i.castSucc) ^ 2 else 0) = (x i.succ - x i.castSucc) ^ 2 := fun i => by
    rw [dif_pos (by simp)]; rfl
  rw [Finset.sum_congr rfl fun i _ => h3 i, dif_neg (by simp), add_zero]
  rfl

/-- **A ring with the flip is at rest only with every cell at `i`**, the closed hole. -/
theorem cannot_stand (x : Fin (n + 1) → ℝ) : couplingLink (flipAt n (Fin.last n)) (fun j => vert (x j)) = 0 ↔ ∀ j, x j = 0 := by
  rw [coupling_sign]
  constructor
  · intro h j
    have h1 := YMCentre.Compactified.antiperiodic_sup_bound (n + 1) (by omega) x j
    rw [h] at h1
    have h2 : (0 : ℝ) < 4 / ((n + 1 : ℕ) : ℝ) := by positivity
    have h3 : x j ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x j)]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
  · intro h
    have : x = fun _ => 0 := funext h
    rw [this, YMCentre.Compactified.antiperiodicCycleEnergy_const]; norm_num

/-! ## 6. The one statement, with the travel -/

/-- **One flip, and how it moves.** -/
structure Statement : Prop extends RH.OneFlip.Statement where
  /-- The flip is handed to the next link for nothing; the cell it passes goes to its flip. -/
  handed : ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin (n + 1)) (y : Fin (n + 1) → ℍ),
    couplingLink (flipAt n (finRotate (n + 1) i)) (fun j => if j = finRotate (n + 1) i then flipW • y j else y j) = couplingLink (flipAt n i) y
  /-- It travels: a motion of the ring in which every cell does what the one before it did a moment earlier, and is flipped in the time `π/ω`. -/
  travels : ∀ (A c : ℝ) (n k : ℕ), 0 < c → k ≤ n →
    RingMotion (n := n) (fun _ => c ^ 2) (flipAt n (Fin.last n)) (shapes A c n k) (fun _ _ => 0) (fun t j => waveV A c n k t ((j : ℕ) : ℤ)) ∧
      (∀ t j, shapes A c n k (t + turn n k / freq c n k) (finRotate (n + 1) j) = flipAt n (Fin.last n) j • shapes A c n k t j) ∧
      ∀ t j, shapes A c n k (t + Real.pi / freq c n k) j = ModularGroup.S • shapes A c n k t j
  /-- At the speed of light, as the cells become many. -/
  speed : ∀ (c : ℝ) (k : ℕ), Tendsto (fun n : ℕ => freq c n k / turn n k) atTop (𝓝 c)
  /-- One quantum of it is `h/2` times the rate at which a cell is flipped. -/
  quantum : ∀ (c : ℝ) (n k : ℕ), 0 < c → k ≤ n → freq c n k = planckH / 2 * (1 / (Real.pi / freq c n k))
  /-- Times the time light takes to go round, an odd number of `h/2`. -/
  half : ∀ (c : ℝ), 0 < c → ∀ k : ℕ, Tendsto (fun n : ℕ => freq c n k * (((n : ℝ) + 1) / c)) atTop (𝓝 ((2 * k + 1) * (planckH / 2)))
  /-- It stands still only with every cell at the closed hole. -/
  still : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), couplingLink (flipAt n (Fin.last n)) (fun j => vert (x j)) = 0 ↔ ∀ j, x j = 0

/-- **One flip, one law, and its motion, with no hypothesis.** -/
theorem one_flip_moves : Statement where
  toStatement := RH.OneFlip.one_flip
  handed _ hn i y := handed_on hn i y
  travels A c n k hc hk := by
    obtain ⟨h1, h2, -, h4, -⟩ := flip_travels (n := n) (k := k) A hc hk one_pos
    exact ⟨h1, h2, fun t j => (h4 t j).1⟩
  speed := speed_of_light
  quantum _ _ _ hc hk := energy_is_flip_rate hc hk
  half _ hc k := half_quantum hc k
  still _ x := cannot_stand x

end RH.Travel

end
