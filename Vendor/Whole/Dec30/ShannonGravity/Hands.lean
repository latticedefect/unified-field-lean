import Vendor.Whole.Dec30.ShannonGravity.QuantumFlip
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Photon

/-!
# The two hands: every quantum of the ring with the flip has a half spin, forward and backward cost the same on the ring, and the bulk of a hole that spins tells them apart

Tom, 2026-12-31: "its a flip and rotate no?"; "and we have chiralisty so bulk prograde retrograde"; "the flip is the j".

* **Flip and rotate.** `Turn` moves the whole ring on by one cell, and changes the sign in the link of the flip. It is a symmetry (`Turn_Ham`), and **`once_round_is_the_flip`**: `N` of them, once round, are the flip of every cell. So the flip is the rotation once round, `e^{−2πiJ}` for the spin `J` of the ring, and on one quantum it is `−1` (`round_phase`), as once round is
  for the qubit (`turn_round`).
* **`quanta_spin`**: the states of `whole_flips`: for a list `L` of waves, the energy is the floor and `h/2` times the rate for each, and one cell on gives the factor `e^{−2πi J/N}` with `J = ∑ (k + ½)`: each quantum has the spin `k + ½`. So an odd number of them has a half spin and changes sign once round, an even number a whole one and does not.
* **`two_hands`**: the wave `n − k` is the wave `k` run backward, with the same frequency, and its spin is `−(k + ½)` up to `N`, a whole number of times round. So the ring has them in pairs, forward and backward, at one price, and the lowest pair (**`lowest_pair`**) has the spins `½` and `−½`: the two values of the qubit (`two_values`).
* **`bulk_splits_the_hands`**: round a hole that spins the two hands are not at one price. A circle of light that goes with the spin is inside `3M`, one that goes against it is outside, and it goes round slower; without spin both are at `3M` (the tree's `schwarzschild_photon_iff`), and at the closed hole they are at `M`, at the rate `1/2M`, and at
  `4M`, at `1/7M` (`geodesic_extremal_meet`, `geodesic_extremal_retrograde`). The tree's `chirality_reversal` has the two hands in the interior as `θ − u` and `θ + u`, `u` the time there, and time reversal exchanges them.

**Triviality check.** `quanta_spin` is the angular momentum of the half waves of `Travel.lean`, `turn · N/2π = k + ½`. What it says is that the spin of the ring with the flip is a half for each quantum because the ring closes with a sign: `2π(k + ½)` is `(2k + 1)` times `h/2` (`ħ = 1`).

**Where it is written.** `scripts/explainer/STORYBOARD_3B1B.md` has this picture, with its Lean. IV.3: an arrow carried round the ring comes back upside down after one lap and right after two, "the way waves of matter do" (`RH.FlipTemperature.flip_pow`, `flipRate_eq_temp`, 8 November). III.4 and V.2: light sent both ways round a ring of
mirrors, and the drag; a wave `(ω, m)` moves the hole by `ω − mΩ₊` (`RH.PenroseProcess.superradiant_iff_area`, `RH.GravityLaw.Greybody.hole_area_change`), so the two hands `m` and `−m` of one frequency are split by `2mΩ₊`. V.10: the two hands of the hole's own curvature, their centres two spins apart (`RH.DiracTwistor.hand_values`).

The two rates of light on the ring of mirrors, and the split of the lowest pair by the drag, are in `MirrorRing.lean`. The shapes in the hole's own metric are in `KerrTorus`, `KerrInterior`, `KerrWhole` and `HoleLimit` (24 December).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.Hands

open Finset RH.Oscillators RH.Travel RH.QuantumFlip
open scoped ComplexConjugate
open RH.FrobeniusAxes (planckH)
open RH.GravityLaw.KerrGeodesic RH.GravityLaw.Horizon RH.QueensKerr

variable {n : ℕ}

/-! ## 1. One cell on -/

/-- The field one cell on, with the sign of the flip in its link. -/
def adv (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.pi fun j => sgn (-1) n j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (finRotate (n + 1) j)

theorem adv_apply (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : adv n x j = sgn (-1) n j * x (finRotate (n + 1) j) := rfl

theorem sgn_sq (j : Fin (n + 1)) : sgn (-1) n j * sgn (-1) n j = 1 := by unfold sgn; split_ifs <;> norm_num

/-- `m` cells on. -/
theorem adv_iter (m : ℕ) (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : (adv n)^[m] x j = (-1) ^ (((j : ℕ) + m) / (n + 1)) * x ⟨((j : ℕ) + m) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ := by
  induction m generalizing j with
  | zero =>
    have h1 : ((j : ℕ) + 0) / (n + 1) = 0 := Nat.div_eq_of_lt j.isLt
    have h2 : (⟨((j : ℕ) + 0) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1)) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [h1, h2]; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', adv_apply, ih]
    by_cases hj : j = Fin.last n
    · subst hj
      have e1 : ((Fin.last n : Fin (n + 1)) : ℕ) + (m + 1) = m + (n + 1) := by rw [Fin.val_last]; ring
      have e2 : ((finRotate (n + 1) (Fin.last n) : Fin (n + 1)) : ℕ) + m = m := by rw [finRotate_last]; simp
      simp only [e1, e2, sgn, if_true, Nat.add_div_right _ n.succ_pos, Nat.add_mod_right, pow_succ]
      ring
    · have e2 : ((finRotate (n + 1) j : Fin (n + 1)) : ℕ) + m = (j : ℕ) + (m + 1) := by rw [coe_finRotate_of_ne_last hj]; ring
      simp only [e2, sgn, if_neg hj, one_mul]

/-- **One cell on**, as an operator. -/
def Turn (n : ℕ) : Module.End ℂ (Sm (Fin (n + 1))) where
  toFun F := ⟨fun x => F.1 (adv n x), ((sm_smooth F).comp (adv n).contDiff : ContDiff ℝ _ fun x => F.1 (adv n x))⟩
  map_add' F G := by ext x; rfl
  map_smul' a F := by ext x; rfl

theorem Turn_pow (m : ℕ) (F : Sm (Fin (n + 1))) (x : Fin (n + 1) → ℝ) : ((Turn n ^ m) F).1 x = F.1 ((adv n)^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    show ((Turn n ^ m) F).1 (adv n x) = _
    rw [ih, Function.iterate_succ_apply]

/-- **Once round is the flip.** -/
theorem once_round_is_the_flip (n : ℕ) : Turn n ^ (n + 1) = Flip := by
  ext F x
  rw [Turn_pow]
  show F.1 _ = F.1 (-x)
  refine congrArg F.1 (funext fun j => ?_)
  have h1 : ((j : ℕ) + (n + 1)) / (n + 1) = 1 := by rw [Nat.add_div_right _ n.succ_pos, Nat.div_eq_of_lt j.isLt]
  have h2 : (⟨((j : ℕ) + (n + 1)) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1)) = j := Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
  rw [adv_iter, h1, h2]; simp

theorem Turn_X (j : Fin (n + 1)) : Turn n * X j = (sgn (-1) n j : ℂ) • (X (finRotate (n + 1) j) * Turn n) := by
  ext F x
  show ((adv n x j : ℝ) : ℂ) * F.1 (adv n x) = (sgn (-1) n j : ℂ) * ((x (finRotate (n + 1) j) : ℂ) * F.1 (adv n x))
  rw [adv_apply]; push_cast; ring

theorem Turn_D (j : Fin (n + 1)) : Turn n * D j = (sgn (-1) n j : ℂ) • (D (finRotate (n + 1) j) * Turn n) := by
  ext F x
  have h : HasFDerivAt (fun x => F.1 (adv n x)) ((fderiv ℝ F.1 (adv n x)).comp (adv n)) x := (sm_diff F (adv n x)).hasFDerivAt.comp x (adv n).hasFDerivAt
  have e : adv n (Pi.single (finRotate (n + 1) j) 1) = sgn (-1) n j • (Pi.single j 1 : Fin (n + 1) → ℝ) := by
    funext l
    rw [adv_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hl : l = j
    · subst hl; simp
    · have : finRotate (n + 1) l ≠ finRotate (n + 1) j := fun h => hl ((finRotate (n + 1)).injective h)
      simp [hl, this]
  show fderiv ℝ F.1 (adv n x) (Pi.single j 1) = (sgn (-1) n j : ℂ) * fderiv ℝ (fun x => F.1 (adv n x)) x (Pi.single (finRotate (n + 1) j) 1)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, e, map_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, sgn_sq, Complex.ofReal_one, one_mul]

/-- **It is a symmetry**: the ring with the flip in it is the same from every cell. -/
theorem Turn_Ham (ħ c : ℝ) (n : ℕ) : Turn n * Ham ħ c (M (-1) n) = Ham ħ c (M (-1) n) * Turn n := by
  have h1 : Turn n * Lap = Lap * Turn n := by
    have h : ∀ j, Turn n * (D j * D j) = D (finRotate (n + 1) j) * D (finRotate (n + 1) j) * Turn n := fun j => by
      rw [← mul_assoc, Turn_D, smul_mul_assoc, mul_assoc, Turn_D, mul_smul_comm, smul_smul, ← Complex.ofReal_mul, sgn_sq, Complex.ofReal_one, one_smul, mul_assoc]
    simp only [Lap, Finset.mul_sum, Finset.sum_mul, h]
    exact Equiv.sum_comp (finRotate (n + 1)) fun j => D j * D j * Turn n
  have h2 : Turn n * Spr (M (-1) n) = Spr (M (-1) n) * Turn n := by
    ext F x
    show (Spr (M (-1) n) F).1 (adv n x) = (Spr (M (-1) n) (Turn n F)).1 x
    rw [Spr_form, Spr_form]
    show _ * F.1 (adv n x) = _ * F.1 (adv n x)
    congr 2
    rw [← Equiv.sum_comp (finRotate (n + 1)) fun k => (x k - sgn (-1) n k * x (finRotate (n + 1) k)) ^ 2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adv_apply, adv_apply]
    linear_combination (x (finRotate (n + 1) k) - sgn (-1) n (finRotate (n + 1) k) * x (finRotate (n + 1) (finRotate (n + 1) k))) ^ 2 * sgn_sq k
  simp only [Ham, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2]

/-! ## 2. The spin of a quantum -/

/-- The factor of the wave `k` from a cell to the next, backward. -/
def ph (n k : ℕ) : ℂ := Complex.exp (((-(turn n k) : ℝ) : ℂ) * Complex.I)

theorem uu_next (n k : ℕ) (j : Fin (n + 1)) : (sgn (-1) n j : ℂ) * uu 1 n k j = ph n k * uu 1 n k (finRotate (n + 1) j) := by
  by_cases hj : j = Fin.last n
  · subst hj
    rw [sgn, if_pos rfl, finRotate_last, uu, uu, ph, ← Complex.exp_add, Fin.val_zero, Fin.val_last, ang_one]
    have h := turn_round n k
    have e : ((turn n k * (n : ℝ) : ℝ) : ℂ) * Complex.I = (((-(turn n k) : ℝ) : ℂ) * Complex.I + ((turn n k * ((0 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) + (Real.pi * Complex.I + (k : ℤ) * (2 * Real.pi * Complex.I)) := by
      have h' : (turn n k * (n : ℝ) : ℝ) = -(turn n k) + (Real.pi + k * (2 * Real.pi)) := by linear_combination h
      rw [h']; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_add (Real.pi * Complex.I), Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]; push_cast; ring
  · rw [sgn, if_neg hj, uu, uu, ph, ← Complex.exp_add, coe_finRotate_of_ne_last hj, ang_one, Complex.ofReal_one, one_mul]
    congr 1; push_cast; ring

theorem ph_conj (n k : ℕ) : ph n k * conj (ph n k) = 1 := by rw [Complex.mul_conj', ph, Complex.norm_exp_ofReal_mul_I]; norm_num

theorem Turn_Up (ħ c ν : ℝ) (n k : ℕ) : Turn n * Up ħ c ν (uu 1 n k) = ph n k • (Up ħ c ν (uu 1 n k) * Turn n) := by
  have h1 : Turn n * Xv (uu 1 n k) = ph n k • (Xv (uu 1 n k) * Turn n) := by
    simp only [Xv, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Turn_X, Finset.smul_sum, smul_smul]
    rw [← Equiv.sum_comp (finRotate (n + 1)) fun i => (ph n k * uu 1 n k i) • (X i * Turn n)]
    exact Finset.sum_congr rfl fun i _ => by rw [← uu_next, mul_comm]
  have h2 : Turn n * Dv (uu 1 n k) = ph n k • (Dv (uu 1 n k) * Turn n) := by
    simp only [Dv, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Turn_D, Finset.smul_sum, smul_smul]
    rw [← Equiv.sum_comp (finRotate (n + 1)) fun i => (ph n k * uu 1 n k i) • (D i * Turn n)]
    exact Finset.sum_congr rfl fun i _ => by rw [← uu_next, mul_comm]
  simp only [Up, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
  module

/-- The bell is the same from every cell: it has no spin. -/
theorem Turn_bell (ħ c : ℝ) {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hpos : ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ i, x i * ∑ j, K i j * x j) (hKM : K * K = M (-1) n) : Turn n (bell ħ c K) = bell ħ c K := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hs := root_spec (s := 1) (ν := fun k => 2 * Real.sin (ang 1 n k / 2)) (root_waves hpos hKM)
  have hK : ∀ i j, sgn (-1) n i * sgn (-1) n j * K i j = K (finRotate (n + 1) i) (finRotate (n + 1) j) := fun i j => by
    have h : ((sgn (-1) n i * sgn (-1) n j * K i j : ℝ) : ℂ) * ((n : ℂ) + 1) = (K (finRotate (n + 1) i) (finRotate (n + 1) j) : ℂ) * ((n : ℂ) + 1) := by
      rw [hs, Complex.ofReal_mul, mul_assoc, hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := uu_next n k i
      have h2 := congrArg conj (uu_next n k j)
      rw [map_mul, map_mul, Complex.conj_ofReal] at h2
      have h3 := ph_conj n k
      push_cast
      calc _ = 2 * Complex.sin (((ang 1 n k : ℝ) : ℂ) / 2) * (((sgn (-1) n i : ℂ) * uu 1 n k i) * ((sgn (-1) n j : ℂ) * conj (uu 1 n k j))) := by ring
        _ = 2 * Complex.sin (((ang 1 n k : ℝ) : ℂ) / 2) * ((ph n k * conj (ph n k)) * (uu 1 n k (finRotate (n + 1) i) * conj (uu 1 n k (finRotate (n + 1) j)))) := by rw [h1, h2]; ring
        _ = _ := by rw [h3, one_mul]
    exact_mod_cast mul_right_cancel₀ hn h
  ext x
  show ((Real.exp (bellE ħ c K (adv n x)) : ℝ) : ℂ) = ((Real.exp (bellE ħ c K x) : ℝ) : ℂ)
  congr 2
  unfold bellE
  congr 1
  rw [← Equiv.sum_comp (finRotate (n + 1)) fun i => ∑ j, K i j * (x i * x j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (finRotate (n + 1)) fun j => K (finRotate (n + 1) i) j * (x (finRotate (n + 1) i) * x j)]
  exact Finset.sum_congr rfl fun j _ => by rw [adv_apply, adv_apply, ← hK]; ring

/-- The spin of a list of waves, `∑ (k + ½)`. -/
def spinOf (L : List ℕ) : ℝ := (L.map fun k : ℕ => (k : ℝ) + 1 / 2).sum

/-- **Every quantum of the ring with the flip has the energy `h/2` times its rate and the spin `k + ½`.** -/
theorem quanta_spin {ħ c : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (n : ℕ) : ∃ Ψ : List ℕ → Sm (Fin (n + 1)), ∀ L : List ℕ, (∀ k ∈ L, k ≤ n) →
    Ψ L ≠ 0 ∧ Ham ħ c (M (-1) n) (Ψ L) = ((ħ * c / Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) + (L.map fun k => ħ * planckH / 2 * (1 / (Real.pi / freq c n k))).sum : ℝ) : ℂ) • Ψ L ∧
      Turn n (Ψ L) = Complex.exp (((-(2 * Real.pi * spinOf L / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) • Ψ L := by
  obtain ⟨K, hK, hpos, hKM⟩ := root (-1) n
  refine ⟨flips ħ c n K, fun L hL => ?_⟩
  obtain ⟨h1, h2, -⟩ := flips_levels hħ hc hK hpos hKM L hL
  refine ⟨h1, h2, ?_⟩
  clear h1 h2 hL
  induction L with
  | nil =>
    have h := Turn_bell ħ c hpos hKM
    simpa [flips, ups, spinOf] using h
  | cons k L ih =>
    have h := congrArg (fun T : Module.End ℂ (Sm (Fin (n + 1))) => T (flips ħ c n K L)) (Turn_Up ħ c (2 * Real.sin (turn n k / 2)) n k)
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
    have e : flips ħ c n K (k :: L) = Up ħ c (2 * Real.sin (turn n k / 2)) (uu 1 n k) (flips ħ c n K L) := rfl
    rw [e, h, ih, map_smul, smul_smul, ph, ← Complex.exp_add]
    congr 2
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have e2 : -(2 * Real.pi * spinOf (k :: L) / ((n : ℝ) + 1)) = -(turn n k) + -(2 * Real.pi * spinOf L / ((n : ℝ) + 1)) := by
      rw [spinOf, List.map_cons, List.sum_cons, ← spinOf, turn]; field_simp; ring
    rw [e2]; push_cast; ring

/-- Once round, a list of waves has the phase `e^{−2πiJ}`, and that is `−1` to the number of them. -/
theorem round_phase (L : List ℕ) : Complex.exp (((-(2 * Real.pi * spinOf L) : ℝ) : ℂ) * Complex.I) = (-1) ^ L.length := by
  induction L with
  | nil => simp [spinOf]
  | cons k L ih =>
    have e2 : ((-(2 * Real.pi * spinOf (k :: L)) : ℝ) : ℂ) * Complex.I = ((-(2 * Real.pi * spinOf L) : ℝ) : ℂ) * Complex.I + (Real.pi * Complex.I + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      rw [spinOf, List.map_cons, List.sum_cons, ← spinOf]; push_cast; ring
    rw [e2, Complex.exp_add, ih, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, List.length_cons, pow_succ, mul_one]

/-! ## 3. The two hands on the ring -/

/-- **The two hands**: the wave `n − k` is the wave `k` run backward, at the same frequency; its spin is `−(k + ½)` but for once round the ring's `N`. -/
theorem two_hands {k : ℕ} (hk : k ≤ n) (A c : ℝ) :
    freq c n (n - k) = freq c n k ∧ (∀ j, uu 1 n (n - k) j = conj (uu 1 n k j)) ∧ (∀ t m, Travel.wave A c n k t m = A * Real.cos (turn n k * m - freq c n k * t) ∧ Travel.wave A c n (n - k) t m = A * Real.cos (turn n k * m + freq c n k * t)) ∧
      ((n - k : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1) - ((k : ℝ) + 1 / 2) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : turn n (n - k) = 2 * Real.pi - turn n k := by unfold turn; rw [Nat.cast_sub hk]; field_simp; ring
  have h2 : freq c n (n - k) = freq c n k := by
    unfold freq
    rw [h1, show (2 * Real.pi - turn n k) / 2 = Real.pi - turn n k / 2 by ring, Real.sin_pi_sub]
  refine ⟨h2, fun j => ?_, fun t m => ⟨rfl, ?_⟩, by rw [Nat.cast_sub hk]; ring⟩
  · rw [uu, uu, ← Complex.exp_conj, ang_one, ang_one, h1]
    have e : (((2 * Real.pi - turn n k) * ((j : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I = conj (((turn n k * ((j : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) + (((j : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [Travel.wave, h1, h2]
    have e : (2 * Real.pi - turn n k) * m - freq c n k * t = -(turn n k * m + freq c n k * t) + m * (2 * Real.pi) := by ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- **The lowest pair is the qubit**: no wave is slower than `0` and `n`, whose spins are `½` and, but for once round, `−½`. -/
theorem lowest_pair {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≤ n) : freq c n 0 ≤ freq c n k ∧ freq c n n = freq c n 0 ∧ spinOf [0] = 1 / 2 ∧ spinOf [n] = ((n : ℝ) + 1) - 1 / 2 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpi := Real.pi_pos
  refine ⟨?_, by simpa using (two_hands (Nat.zero_le n) 1 c).1, by simp [spinOf], by simp only [spinOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring⟩
  have key : ∀ k : ℕ, turn n k / 2 ≤ Real.pi / 2 → freq c n 0 ≤ freq c n k := fun k h => by
    unfold freq
    refine mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ h ?_) (by positivity)
    · have := turn_pos n 0; linarith
    · unfold turn
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      gcongr
      exact Nat.zero_le k
  by_cases h : turn n k / 2 ≤ Real.pi / 2
  · exact key k h
  · have h1 : turn n (n - k) = 2 * Real.pi - turn n k := by unfold turn; rw [Nat.cast_sub hk]; field_simp; ring
    have h2 := key (n - k) (by rw [h1]; push Not at h; linarith)
    rwa [(two_hands hk 1 c).1] at h2

/-! ## 4. The two hands round a hole -/

/-- **The bulk splits the hands.** Round a hole of mass `M` that spins, `a > 0`, a circle of light in the equator that goes with the spin is inside `3M` and one that goes against it is outside; so the one is inside the other and goes round faster. -/
theorem bulk_splits_the_hands {M a : ℝ} (hM : 0 < M) (ha : 0 < a) :
    (∀ r Ω : ℝ, 0 < r → IsNullGeodesic (kerrIn M a) (fun s => ![s, r, Real.pi / 2, Ω * s]) → (0 < Ω → r < 3 * M) ∧ (Ω < 0 → 3 * M < r)) ∧
      ∀ r r' Ω Ω' : ℝ, 0 < r → 0 < r' → 0 < Ω → Ω' < 0 → IsNullGeodesic (kerrIn M a) (fun s => ![s, r, Real.pi / 2, Ω * s]) → IsNullGeodesic (kerrIn M a) (fun s => ![s, r', Real.pi / 2, Ω' * s]) → r < r' ∧ -Ω' < Ω := by
  have key : ∀ r Ω : ℝ, 0 < r → IsNullGeodesic (kerrIn M a) (fun s => ![s, r, Real.pi / 2, Ω * s]) → (0 < Ω → r < 3 * M) ∧ (Ω < 0 → 3 * M < r) := fun r Ω hr h => by
    obtain ⟨h1, h2⟩ := (nullOrbit_In_iff hr.ne').1 h
    have h3 : r ^ 2 * (r - 3 * M) * Ω ^ 2 = 2 * a * M * Ω * (a * Ω - 1) := by linear_combination h1 - M * h2
    have hr2 : 0 < r ^ 2 := by positivity
    constructor
    · intro hΩ
      have h4 : a * Ω < 1 := by
        by_contra hge
        push Not at hge
        nlinarith [mul_pos hr2 (pow_pos hΩ 2), mul_self_nonneg (a * Ω - 1)]
      have h5 : r ^ 2 * (r - 3 * M) * Ω ^ 2 < 0 := by
        rw [h3]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
      by_contra hge
      push Not at hge
      have : 0 ≤ r ^ 2 * (r - 3 * M) * Ω ^ 2 := by have : 0 ≤ r - 3 * M := by linarith
                                                   positivity
      linarith
    · intro hΩ
      have h5 : 0 < r ^ 2 * (r - 3 * M) * Ω ^ 2 := by
        rw [h3]
        have : 0 < a * M := by positivity
        nlinarith [mul_pos this (neg_pos.2 hΩ), mul_pos (mul_pos this (neg_pos.2 hΩ)) (mul_pos ha (neg_pos.2 hΩ))]
      by_contra hle
      push Not at hle
      have h6 : 0 ≤ r ^ 2 * (3 * M - r) * Ω ^ 2 := by have : 0 ≤ 3 * M - r := by linarith
                                                      positivity
      nlinarith
  refine ⟨key, fun r r' Ω Ω' hr hr' hΩ hΩ' h h' => ?_⟩
  have h1 := (key r Ω hr h).1 hΩ
  have h2 := (key r' Ω' hr' h').2 hΩ'
  have h3 : r < r' := h1.trans h2
  refine ⟨h3, ?_⟩
  have h4 := ((nullOrbit_In_iff hr.ne').1 h).2
  have h5 := ((nullOrbit_In_iff hr'.ne').1 h').2
  by_contra hle
  push Not at hle
  have h6 : Ω ^ 2 ≤ Ω' ^ 2 := by nlinarith
  have h7 : 3 * r ^ 2 + a ^ 2 < 3 * r' ^ 2 + a ^ 2 := by nlinarith
  have h8 : 0 < Ω ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 3 * r' ^ 2 + a ^ 2), mul_lt_mul_of_pos_right h7 h8]

end RH.Hands

end
