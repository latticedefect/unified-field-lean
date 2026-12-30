import Vendor.Whole.Dec30.TwinLink.FramesChain
import Vendor.Whole.Dec30.TwinLink.HurwitzFrames
import Vendor.Whole.Dec29.TwistedTorus.Quat

/-!
# The twelve frames are the spin-`11/2` states kind by kind, under the Hurwitz units

Tom, 2026-12-30: "wire the frames into the spin states kind by kind".

`Seed.lean` left open "that the twelve contacts *are* the twelve states of the spin": the 144 pairs of contacts and the 144 harmonics of
degree `0, …, 11` (the pairs of spin-`11/2` states, `pair_character`) have the same number and the same split into five and seven, but under
the cube's moves the seven split `3, 2, 2` on the contacts (`ringing_seven`) and `2, 4, 1` on the harmonics (`seven_signed`).

The group decides it. A unit quaternion `x` is an element `rt x` of `SU(2)` (`RH.TwistedTorus.rt`), and the spin-`11/2` character there is
the Chebyshev value `U₁₁(Re x)` (`chiK`). The kinds that match are those of the 24 Hurwitz units, the binary tetrahedral group, which is the
symmetry the jitterbug keeps at every stage from the icosahedron to the cuboctahedron:

* **`spin_hurwitz`**: on the Hurwitz units the spin-`11/2` character is `12` at `1`, `−12` at `−1` and `0` at the other 22.
* **`spin_frames_kind_by_kind`**: so it is the character of the twelve frames (12 fixed by `±1`, none by the others, `fixed_frames_hurwitz`)
  times the central sign, and on pairs the two are equal: `Σ_{ℓ < 12} χ_{2ℓ} = χ_{11/2}² = (frames fixed)²` at every Hurwitz unit. Equal
  characters on the group mean every kind of the binary tetrahedral group appears equally often in the pairs of frames and in the
  harmonics up to degree 11 (by orthogonality: the four kinds `1, 1′, 1″, 3` of the tetrahedral group 12, 12, 12 and 36 times).
* **`icosahedral_mismatch`**: under all 120 icosian units they part: the pairs of frames have `Σ (fixed)² = 120 · 4` (`seed_unsigned`, four
  invariant patterns), the harmonics up to 11 have `Σ χ_{11/2}² = 120 · 3` (three invariants). The frames see one invariant pairing more.
* **`spin_frames_chain`**: with the twin link, the frames, the torsor (`frames_torsor`: two Hurwitz units between any two frames), the
  tree's cube counts (`ringing_seven`, `seven_signed`), and the vacuum `11 + 1`.

**What was there**, used by name: `chiK` (Toy2D: `U_k(½ Re tr)`), `RH.SeedShell.pair_character`, `seed_unsigned` (Dec27);
`RH.TwistedTorus.qu`, `rt`, `qu_rt`, `plaq_eq` (Dec29: `SU(2)` as the unit quaternions); `RH.TwelveRound.ringing_seven`,
`RH.OneUnit.seven_signed` (Dec26); `hurwitz`, `fixed_frames_hurwitz`, `frames_torsor`, `hurwitz_x0`, `units_x0`, `chiA_sum`, `chiB_sum`
(`HurwitzFrames.lean`); `frames_twin_chain` pieces (joins 436, 479, 487); Mathlib's `Polynomial.Chebyshev.U_real_cos`, `U_eval_one`,
`U_eval_neg_one`, `U_eval_zero_of_odd`, `U_eval_neg`.

**Triviality check.** `spin_hurwitz` is the Chebyshev identity `U₁₁(cos θ) sin θ = sin 12θ` at `θ = π/3, 2π/3` (and `U₁₁(0) = 0`,
`U₁₁(±1) = ±12`); `fixed_frames_hurwitz` is a kernel count. The content: the twelve frames and the twelve spin states carry the same
representation of the Hurwitz units up to the central sign, and identical ones on pairs, while the icosian units and the cube's moves tell
them apart. Not here: an explicit equivariant map from the frames to the spin states (the characters fix its existence on pairs; a choice is
not made); why 13 is prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell StatementsV3 RH.TwistedTorus Polynomial.Chebyshev
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => Real.goldenRatio

/-! ### The spin character of a unit quaternion -/

theorem halfReTr_qu (g : SUN 2) : YMCentre.Compactified.halfReTr g = (qu g).re := by
  have h := plaq_eq g
  unfold RH.TransferOperator.plaq at h
  unfold YMCentre.Compactified.halfReTr
  push_cast at h
  linarith

theorem qu_rt_unit {x : Quaternion ℝ} (hx : Quaternion.normSq x = 1) : qu (rt x) = x := by
  have hn : ‖x‖ = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self x
    nlinarith [norm_nonneg x]
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [qu_rt hx0, hn, inv_one, one_smul]

/-- **The spin-`k/2` character at a unit quaternion is `U_k` of its real part.** -/
theorem chiK_rt {x : Quaternion ℝ} (hx : Quaternion.normSq x = 1) (k : ℕ) : YMCentre.Toy2D.chiK k (rt x) = (U ℝ (k : ℤ)).eval x.re := by
  unfold YMCentre.Toy2D.chiK
  rw [halfReTr_qu, qu_rt_unit hx]

theorem U11_neg (x : ℝ) : (U ℝ ((11 : ℕ) : ℤ)).eval (-x) = -(U ℝ ((11 : ℕ) : ℤ)).eval x := by
  rw [U_eval_neg, Int.negOnePow_odd _ ⟨5, by norm_num⟩]
  simp

theorem U11_one : (U ℝ ((11 : ℕ) : ℤ)).eval 1 = 12 := by
  rw [U_eval_one]; norm_num

theorem U11_zero : (U ℝ ((11 : ℕ) : ℤ)).eval 0 = 0 := U_eval_zero_of_odd ℝ ⟨5, by norm_num⟩

theorem U11_half : (U ℝ ((11 : ℕ) : ℤ)).eval (1 / 2) = 0 := by
  have h := U_real_cos (π / 3) ((11 : ℕ) : ℤ)
  rw [Real.cos_pi_div_three] at h
  rw [show (((11 : ℕ) : ℤ) : ℝ) + 1 = 12 by norm_num, show (12 : ℝ) * (π / 3) = ((4 : ℕ) : ℝ) * π by push_cast; ring,
    Real.sin_nat_mul_pi] at h
  exact (mul_eq_zero.1 h).resolve_right (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

theorem cos_pi_div_five_gold : Real.cos (π / 5) = φ / 2 := by
  rw [Real.cos_pi_div_five, Real.goldenRatio]; ring

theorem sin_pi_div_five_ne : Real.sin (π / 5) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

theorem U11_gold : (U ℝ ((11 : ℕ) : ℤ)).eval (φ / 2) = φ := by
  have h := U_real_cos (π / 5) ((11 : ℕ) : ℤ)
  rw [cos_pi_div_five_gold, show (((11 : ℕ) : ℤ) : ℝ) + 1 = 12 by norm_num,
    show (12 : ℝ) * (π / 5) = 2 * (π / 5) + 2 * π by ring, Real.sin_add_two_pi, Real.sin_two_mul, cos_pi_div_five_gold] at h
  exact mul_right_cancel₀ sin_pi_div_five_ne (h.trans (by ring))

theorem U11_gold_inv : (U ℝ ((11 : ℕ) : ℤ)).eval ((φ - 1) / 2) = φ - 1 := by
  have hc : Real.cos (2 * (π / 5)) = (φ - 1) / 2 := by
    rw [Real.cos_two_mul, cos_pi_div_five_gold]; linear_combination (1 / 2 : ℝ) * Real.goldenRatio_sq
  have h := U_real_cos (2 * (π / 5)) ((11 : ℕ) : ℤ)
  rw [hc, show (((11 : ℕ) : ℤ) : ℝ) + 1 = 12 by norm_num,
    show (12 : ℝ) * (2 * (π / 5)) = (π - π / 5) + ((2 : ℕ) : ℝ) * (2 * π) by push_cast; ring, Real.sin_add_nat_mul_two_pi,
    Real.sin_pi_sub, Real.sin_two_mul, cos_pi_div_five_gold] at h
  have h1 : (U ℝ ((11 : ℕ) : ℤ)).eval ((φ - 1) / 2) * φ = 1 := by
    refine mul_right_cancel₀ sin_pi_div_five_ne ?_
    calc (U ℝ ((11 : ℕ) : ℤ)).eval ((φ - 1) / 2) * φ * sin (π / 5)
        = (U ℝ ((11 : ℕ) : ℤ)).eval ((φ - 1) / 2) * (2 * sin (π / 5) * (φ / 2)) := by ring
      _ = sin (π / 5) := h
      _ = 1 * sin (π / 5) := (one_mul _).symm
  have h2 : (φ - 1) * φ = 1 := by linear_combination Real.goldenRatio_sq
  exact mul_right_cancel₀ Real.goldenRatio_ne_zero (h1.trans h2.symm)

theorem unit_normSq {u : Q8} (hu : u ∈ units) : Quaternion.normSq (R φ u) = 1 :=
  Uset_normSq_vendored _ Real.goldenRatio_sq _ ⟨u, hu, rfl⟩

/-! ### On the Hurwitz units -/

/-- **The spin-`11/2` character on the Hurwitz units**: `12` at `1`, `−12` at `−1`, `0` at the other 22. -/
theorem spin_hurwitz {h : Q8} (hh : h ∈ hurwitz) :
    YMCentre.Toy2D.chiK 11 (rt (R φ h)) = if h.x0 = (2, 0) then 12 else if h.x0 = (-2, 0) then -12 else 0 := by
  rw [chiK_rt (unit_normSq (hurwitz_units hh)), R_re_vendored]
  rcases hurwitz_x0 h hh with e | e | e | e | e <;> rw [e]
  · rw [show cv φ (2, 0) = 1 by simp only [cv]; push_cast; ring, U11_one]; norm_num
  · rw [show cv φ (-2, 0) = -1 by simp only [cv]; push_cast; ring, U11_neg, U11_one]; norm_num
  · rw [show cv φ (0, 0) = 0 by simp only [cv]; push_cast; ring, U11_zero]; norm_num
  · rw [show cv φ (1, 0) = 1 / 2 by simp only [cv]; push_cast; ring, U11_half]; norm_num
  · rw [show cv φ (-1, 0) = -(1 / 2) by simp only [cv]; push_cast; ring, U11_neg, U11_half]; norm_num

/-- **Kind by kind.** At every Hurwitz unit the spin-`11/2` character is the number of frames it fixes times the central sign, and on pairs
the two agree exactly: the harmonics up to degree 11 have the character of the pairs of frames. -/
theorem spin_frames_kind_by_kind {h : Q8} (hh : h ∈ hurwitz) :
    YMCentre.Toy2D.chiK 11 (rt (R φ h)) = (if h.x0 = (-2, 0) then -1 else 1) * ((fixedFrames (R φ h)).ncard : ℝ) ∧
    YMCentre.Toy2D.chiK 11 (rt (R φ h)) ^ 2 = ((fixedFrames (R φ h)).ncard : ℝ) ^ 2 ∧
    ∑ l ∈ Finset.range 12, YMCentre.Toy2D.chiK (2 * l) (rt (R φ h)) = ((fixedFrames (R φ h)).ncard : ℝ) ^ 2 := by
  have h1 : YMCentre.Toy2D.chiK 11 (rt (R φ h)) = (if h.x0 = (-2, 0) then -1 else 1) * ((fixedFrames (R φ h)).ncard : ℝ) := by
    rw [spin_hurwitz hh, fixed_frames_hurwitz hh]
    rcases hurwitz_x0 h hh with e | e | e | e | e <;> rw [e] <;> norm_num
  have h2 : YMCentre.Toy2D.chiK 11 (rt (R φ h)) ^ 2 = ((fixedFrames (R φ h)).ncard : ℝ) ^ 2 := by
    rw [h1, mul_pow]; split_ifs <;> norm_num
  exact ⟨h1, h2, by rw [← pair_character, ← sq, h2]⟩

/-! ### Under all 120 units they part -/

theorem sum_lin (L : List Q8) (a b : Q8 → ℤ) :
    (L.map fun u => ((a u : ℤ) : ℝ) + ((b u : ℤ) : ℝ) * φ).sum = (((L.map a).sum : ℤ) : ℝ) + (((L.map b).sum : ℤ) : ℝ) * φ := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

theorem spin_sq_unit {u : Q8} (hu : u ∈ units) :
    YMCentre.Toy2D.chiK 11 (rt (R φ u)) ^ 2 = ((chiA u.x0 : ℤ) : ℝ) + ((chiB u.x0 : ℤ) : ℝ) * φ := by
  rw [chiK_rt (unit_normSq hu), R_re_vendored]
  have hg := Real.goldenRatio_sq
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rcases units_x0 u hu with e | e | e | e | e | e | e | e | e <;> rw [e]
  · rw [show cv φ (2, 0) = 1 by simp only [cv]; push_cast; ring, U11_one]; norm_num [chiA, chiB]
  · rw [show cv φ (-2, 0) = -1 by simp only [cv]; push_cast; ring, U11_neg, U11_one]; norm_num [chiA, chiB]
  · rw [show cv φ (0, 0) = 0 by simp only [cv]; push_cast; ring, U11_zero]; norm_num [chiA, chiB]
  · rw [show cv φ (1, 0) = 1 / 2 by simp only [cv]; push_cast; ring, U11_half]; norm_num [chiA, chiB]
  · rw [show cv φ (-1, 0) = -(1 / 2) by simp only [cv]; push_cast; ring, U11_neg, U11_half]; norm_num [chiA, chiB]
  · rw [show cv φ (0, 1) = φ / 2 by simp only [cv]; push_cast; ring, U11_gold]; norm_num [chiA, chiB]
    linear_combination hg + (-1 / 4 : ℝ) * h5
  · rw [show cv φ (0, -1) = -(φ / 2) by simp only [cv]; push_cast; ring, U11_neg, U11_gold]; norm_num [chiA, chiB]
    linear_combination hg + (-1 / 4 : ℝ) * h5
  · rw [show cv φ (-1, 1) = (φ - 1) / 2 by simp only [cv]; push_cast; ring, U11_gold_inv]; norm_num [chiA, chiB]
    linear_combination hg
  · rw [show cv φ (1, -1) = -((φ - 1) / 2) by simp only [cv]; push_cast; ring, U11_neg, U11_gold_inv]; norm_num [chiA, chiB]
    linear_combination hg

/-- **Under all 120 icosian units the frames and the spin states part**: `Σ (frames fixed)² = 120 · 4` (four invariant pairings), while
`Σ χ_{11/2}² = 120 · 3` (three invariant harmonics below degree 12). -/
theorem icosahedral_mismatch :
    (units.map fun u => (fixedFrames (R φ u)).ncard ^ 2).sum = 120 * 4 ∧
    (units.map fun u => YMCentre.Toy2D.chiK 11 (rt (R φ u)) ^ 2).sum = 120 * 3 := by
  constructor
  · rw [List.map_congr_left (fun u _ => by rw [fixedFrames_ncard])]
    exact seed_unsigned
  · rw [List.map_congr_left (fun u hu => spin_sq_unit hu), sum_lin, chiA_sum, chiB_sum]
    norm_num

/-! ### In the twin chain -/

/-- **The frames and the spin states, kind by kind, in the twin chain.** For every table wave: the twin link; twelve frames, `120 = 12 · 10`;
the frames are a torsor of the Hurwitz units modulo `±1`; at every Hurwitz unit the spin-`11/2` character is the frame character times the
central sign, and the harmonics below degree 12 have the character of the pairs of frames; under all 120 units the two part (`120 · 4`
against `120 · 3`); under the cube's moves the tree's counts (`5, 3, 2, 2` on the contacts, `5` and `2, 4, 1` on the harmonics); and the
twelve is `11 + 1`. -/
theorem spin_frames_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    orbitZ.ncard = 12 ∧ (Uset φ).ncard = orbitZ.ncard * centZ.ncard ∧ hurwitz.length = 24 ∧
    (∀ z ∈ fifths, ∀ z' ∈ fifths, {x | x ∈ hurwitzQ ∧ x * R φ z * star x = R φ z'}.ncard = 2) ∧
    (∀ h ∈ hurwitz, YMCentre.Toy2D.chiK 11 (rt (R φ h)) = (if h.x0 = (-2, 0) then -1 else 1) * ((fixedFrames (R φ h)).ncard : ℝ) ∧
      ∑ l ∈ Finset.range 12, YMCentre.Toy2D.chiK (2 * l) (rt (R φ h)) = ((fixedFrames (R φ h)).ncard : ℝ) ^ 2) ∧
    ((units.map fun u => (fixedFrames (R φ u)).ncard ^ 2).sum = 120 * 4 ∧
      (units.map fun u => YMCentre.Toy2D.chiK 11 (rt (R φ u)) ^ 2).sum = 120 * 3) ∧
    (RH.TwelveRound.ring48 2 0 0 = 48 * 5 ∧ RH.TwelveRound.ring48 2 0 1 = 48 * 3 ∧ RH.TwelveRound.ring48 2 1 0 = 48 * 2 ∧
      RH.TwelveRound.ring48 2 1 1 = 48 * 2) ∧
    (∑ ℓ ∈ Finset.range 12, RH.OneUnit.mult 1 1 ℓ = 5 ∧
      ∑ ℓ ∈ Finset.range 12, (RH.OneUnit.mult 1 (-1) ℓ + RH.OneUnit.mult (-1) 1 ℓ + RH.OneUnit.mult (-1) (-1) ℓ) = 7) ∧
    orbitZ.ncard = 11 + 1 := by
  obtain ⟨hmul, -, h12, -⟩ := orbit_stabiliser
  obtain ⟨-, h0, h1, h2, h3⟩ := RH.TwelveRound.ringing_seven
  obtain ⟨-, -, -, h7, h5⟩ := RH.OneUnit.seven_signed
  exact ⟨wave_twin_link hw, h12, hmul, hurwitz_length, fun z hz z' hz' => frames_torsor hz hz',
    fun h hh => ⟨(spin_frames_kind_by_kind hh).1, (spin_frames_kind_by_kind hh).2.2⟩, icosahedral_mismatch,
    ⟨h0, h1, h2, h3⟩, ⟨h5, h7⟩, h12⟩

end RH.TwinLink
