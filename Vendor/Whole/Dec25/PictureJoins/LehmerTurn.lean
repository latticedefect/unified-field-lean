import Vendor.Whole.Dec25.RootIILimit.HeatBench
import Vendor.Whole.Dec24.LehmerClasses.ClassesKolberg
import Vendor.Whole.Dec24.SpectralShtuka.SpectralLehmer

/-!
# Lehmer is the centre of the band: no prime step of `Δ` is a quarter turn

Tom, 2026-12-25: "what about the lehmer work", then "yes write the lehmer module by hand". Written by hand, no agents.

A step of `SL(2, ℝ)` has three marked values of its trace. The tree had two of them joined to the waves and the lattice
tonight (`TouchHeat.lean`, `HeatBench.lean`): the vacuum's value `(q + 1)/√q`, beyond the band, and the edge `±2` between
turning and scaling. The third is `0`, the centre of the band. This file puts Lehmer's statement there.

* `neg_one_le_boost`, **`boost_eq_neg_one_iff`**: the boost `l²/(4q) − 1` of a value is at least `−1`, and it is `−1`
  exactly when the value is `0`.
* **`sq_eq_neg_one_iff_trace`**: a real `2 × 2` matrix of determinant `1` squares to `−1` exactly when its trace is `0`:
  a quarter turn.
* **`band_ne_zero_iff_rapidity`**, `band_ne_zero_iff_wick`: a value is in the band and not at its centre exactly when
  `|l| = 2√q / cosh u` for a real `u`, that is `|l| = 2√q · cos (gd u)` with the tree's Wick angle. `wick_lt_quarter`:
  `gd u < π/2` for every real `u`, so the centre is the angle no finite rapidity reaches.
* For `Δ`, with `q = p¹¹`: `lehmer_at_iff_boost`, **`lehmerTau_iff_boost`**: Lehmer's statement is that the boost of
  `τ(p)` is never `−1`. `deltaStep p`, the companion matrix of `x² − (τ(p)/√q) x + 1`;
  **`lehmerTau_iff_no_quarter_turn`**: Lehmer's statement is that no `deltaStep p` squares to `−1`;
  **`no_quarter_turn_lt`**: none does below `396156469247999` (`lehmer_lt_396156469247999`).
  **`deligne_lehmer_iff_rapidity`**: Deligne's bound and Lehmer's statement together say that at every prime
  `|τ(p)| = 2 p^{11/2} / cosh u` for a real `u`: a finite real rapidity.
* `dvd_step_energy`: `691` divides `(p¹¹ + 1) − τ(p)`, the vacuum's value less the value of `Δ`, at every prime
  (Ramanujan's congruence, `hram`). `centre_energy`: at the quarter turn the tree's `rotEnergy` is `q + 1`.
* **`boost_line_eq_neg_one_iff`**: on the critical line the boost of `q^ρ + q^{1−ρ}` is `−1` exactly when
  `cos (t log q) = 0`, that is when `t log q` is an odd multiple of `π/2` (`boost_line_eq_neg_one_iff'`).
* `bench_quarter_turn_iff`: the bench of a mode of the linear lattice squares to `−1` at the time `t` exactly when
  `Re α = 0` there.

**How thin each is.** `boost_eq_neg_one_iff` is `l² = 0`. `sq_eq_neg_one_iff_trace` is Cayley and Hamilton's identity for
a `2 × 2` matrix, with `a² = −1` impossible over the reals. The rapidity form is `arcosh`. `deltaStep` is a matrix written
down so that its trace is `τ(p)/√q`; that it squares to `−1` exactly when `τ(p) = 0` is then the lemma before it, so
`lehmerTau_iff_no_quarter_turn` is Lehmer's statement in other words, not a step toward it. The content of the file is
the placement: the same function `boost` that measures the waves' and the lattice's steps has Lehmer's statement at its
least value, and Deligne's bound with Lehmer's statement is one sentence about one real number `u`.

**What the tree already had**, used or cited by name: `LehmerTau` (`Dec13/PhaseIndependence/DeltaAngles.lean`),
`DeligneBound` (`Dec13/Rank16Holonomy/Rank16MassGap.lean`), `lehmer_lt_396156469247999` (`LehmerClasses/ClassesKolberg.lean`),
`hram` (`Dec18/TurokCmHartnollMp/EtaExpansion.lean`), `sqrt_pow_eleven` (`Dec13/PhaseIndependence/ShtukaWire.lean`),
`boost`, `boost_heckePair_line` (`RootIILimit/TouchHeat.lean`), `modeBench`, `det_modeBench`, `trace_modeBench`
(`RootIILimit/HeatBench.lean`), `Band` (`WaveDoors/Band.lean`), `gd`, `cos_gd`, `gd_mem` (`Nov17/YmGapNewer/WickAngle.lean`),
`rotEnergy` (`Nov17/YmGapNewer/LadderGap.lean`). Cited only: `lehmer_at_iff_centre` and `deligne_at_iff_window`
(`SpectralShtuka/SpectralLehmer.lean`: Deligne is the window of the rank-16 gap and Lehmer its centre), which say the same
on the count of lattices; `ownTime_lt`, `ownTime_tendsto` (`RapidityPause/OwnClock.lean`: the Wick angle rises to a quarter
turn and does not reach it); `corner` (`PositiveGeometry/LensFrobenius.lean`: the corner of trace `0` is decided by `ℚ(i)`).

**What is a reading and not a theorem.** That `τ(p) = 0` would be "infinite rapidity on the other clock": the theorem is
only that the values in the band and off its centre are those of the form `2√q / cosh u`. That the quarter turn is "a
quarter of the thermal circle": the theorem is `boost_line_eq_neg_one_iff`, about the pair `q^ρ + q^{1−ρ}` on the line.
The modes of the lattice do pass through quarter turns as the time runs (`bench_quarter_turn_iff` says when), so Lehmer's
statement is not a law of the lattice; it is about which turns the primes pick out.

**Not claimed**: Lehmer's statement beyond the bound already proved in `LehmerClasses`; Deligne's bound, which is a
hypothesis wherever it appears here; anything about the table or about Ramanujan–Petersson.
-/

set_option autoImplicit false

-- `Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean` makes these two global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.PictureJoins.LehmerTurn

open RH.GravityLaw.RootIILimit.Heat (boost boost_heckePair_line modeBench det_modeBench trace_modeBench al)
open RH.GravityLaw.RootIILimit.Free (Mode)
open RH.Rank16Holonomy (tau DeligneBound)
open RH.PhaseIndependence (LehmerTau)
open RH.BoundGivesHeat (heckePair)
open RH.WaveDoors (Band)

/-! ## 1. The centre of the band -/

/-- The boost of a value is at least `−1`. -/
theorem neg_one_le_boost (l : ℝ) {q : ℝ} (hq : 0 < q) : -1 ≤ boost l q := by
  have h : 0 ≤ l ^ 2 / (4 * q) := by positivity
  unfold boost
  linarith

/-- **The centre of the band**: the boost is `−1`, its least value, exactly when the value is `0`. -/
theorem boost_eq_neg_one_iff {l q : ℝ} (hq : 0 < q) : boost l q = -1 ↔ l = 0 := by
  unfold boost
  constructor
  · intro h
    have h1 : l ^ 2 / (4 * q) = 0 := by linarith
    have h4 : (4 * q) ≠ 0 := by positivity
    have h2 : l ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 h1 with h | h
      · exact h
      · exact absurd h h4
    exact (pow_eq_zero_iff two_ne_zero).1 h2
  · rintro rfl
    simp

/-! ## 2. A quarter turn -/

/-- **A real step of determinant `1` squares to `−1` exactly when its trace is `0`.** -/
theorem sq_eq_neg_one_iff_trace {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) : M * M = -1 ↔ M.trace = 0 := by
  rw [Matrix.det_fin_two] at hM
  rw [Matrix.trace_fin_two]
  constructor
  · intro h
    have h00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 = -1 := by
      have := congrFun (congrFun h 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 = 0 := by
      have := congrFun (congrFun h 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    by_contra hne
    have hb : M 0 1 = 0 := by
      have h3 : M 0 1 * (M 0 0 + M 1 1) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h hne
    rw [hb] at h00
    nlinarith [mul_self_nonneg (M 0 0)]
  · intro h
    have hd : M 1 1 = -M 0 0 := by linarith
    rw [hd] at hM
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linarith
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hd]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hd]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hd]
      linarith

/-! ## 3. In the band and off its centre: a finite real rapidity -/

/-- The band in the form `|l| ≤ 2√q`. -/
theorem band_iff_abs_le {l q : ℝ} (hq : 0 ≤ q) : Band l q ↔ |l| ≤ 2 * √q := by
  unfold Band
  have h4 : (2 * √q) ^ 2 = 4 * q := by
    rw [mul_pow, Real.sq_sqrt hq]
    norm_num
  constructor
  · intro h
    have h1 : |l| ^ 2 ≤ (2 * √q) ^ 2 := by
      rw [sq_abs, h4]
      exact h
    exact (abs_le_of_sq_le_sq' h1 (by positivity : (0 : ℝ) ≤ 2 * √q)).2
  · intro h
    calc l ^ 2 = |l| ^ 2 := (sq_abs l).symm
      _ ≤ (2 * √q) ^ 2 := pow_le_pow_left₀ (abs_nonneg l) h 2
      _ = 4 * q := h4

/-- **In the band and not at its centre is a finite real rapidity**: for `q > 0`, `l² ≤ 4q` and `l ≠ 0` exactly when
`|l| = 2√q / cosh u` for a real `u`. -/
theorem band_ne_zero_iff_rapidity {l q : ℝ} (hq : 0 < q) :
    (Band l q ∧ l ≠ 0) ↔ ∃ u : ℝ, |l| = 2 * √q / Real.cosh u := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  rw [band_iff_abs_le hq.le]
  constructor
  · rintro ⟨hb, h0⟩
    have hl : 0 < |l| := abs_pos.2 h0
    refine ⟨Real.arcosh (2 * √q / |l|), ?_⟩
    rw [Real.cosh_arcosh ((one_le_div hl).2 hb)]
    field_simp
  · rintro ⟨u, hu⟩
    have hc : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have hpos : 0 < |l| := by
      rw [hu]
      positivity
    refine ⟨?_, abs_pos.1 hpos⟩
    rw [hu]
    exact div_le_self (by positivity) hc

/-- The same with the tree's Wick angle: `|l| = 2√q · cos (gd u)`. -/
theorem band_ne_zero_iff_wick {l q : ℝ} (hq : 0 < q) :
    (Band l q ∧ l ≠ 0) ↔ ∃ u : ℝ, |l| = 2 * √q * Real.cos (WickAngle.gd u) := by
  rw [band_ne_zero_iff_rapidity hq]
  refine exists_congr fun u => ?_
  rw [WickAngle.cos_gd, mul_one_div]

/-- The Wick angle of a finite rapidity is less than a quarter turn. -/
theorem wick_lt_quarter (u : ℝ) : WickAngle.gd u < Real.pi / 2 := (WickAngle.gd_mem u).2

/-! ## 4. `Δ` -/

/-- Lehmer at one prime: the boost of `τ(p)` at `q = p¹¹` is not `−1`. -/
theorem lehmer_at_iff_boost {p : ℕ} (hp : 0 < p) : tau p ≠ 0 ↔ boost (tau p : ℝ) ((p : ℝ) ^ 11) ≠ -1 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ 11 := by positivity
  rw [Ne, Ne, boost_eq_neg_one_iff hq, Int.cast_eq_zero]

/-- **Lehmer's statement is that the boost of `τ(p)` is never at the centre.** -/
theorem lehmerTau_iff_boost : LehmerTau ↔ ∀ p : ℕ, p.Prime → boost (tau p : ℝ) ((p : ℝ) ^ 11) ≠ -1 :=
  forall₂_congr fun _ hp => lehmer_at_iff_boost hp.pos

/-- The step of `Δ` at `p`: the companion matrix of `x² − (τ(p)/√q) x + 1`, `q = p¹¹`. -/
def deltaStep (p : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := !![(tau p : ℝ) / √((p : ℝ) ^ 11), -1; 1, 0]

theorem det_deltaStep (p : ℕ) : (deltaStep p).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [deltaStep]

theorem trace_deltaStep (p : ℕ) : (deltaStep p).trace = (tau p : ℝ) / √((p : ℝ) ^ 11) := by
  simp [deltaStep, Matrix.trace_fin_two_of]

/-- Lehmer at one prime: the step of `Δ` is not a quarter turn. -/
theorem lehmer_at_iff_no_quarter_turn {p : ℕ} (hp : 0 < p) : tau p ≠ 0 ↔ deltaStep p * deltaStep p ≠ -1 := by
  have hs : √((p : ℝ) ^ 11) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Ne, Ne, sq_eq_neg_one_iff_trace (det_deltaStep p), trace_deltaStep, div_eq_zero_iff]
  simp [hs]

/-- **Lehmer's statement is that no prime step of `Δ` is a quarter turn.** -/
theorem lehmerTau_iff_no_quarter_turn : LehmerTau ↔ ∀ p : ℕ, p.Prime → deltaStep p * deltaStep p ≠ -1 :=
  forall₂_congr fun _ hp => lehmer_at_iff_no_quarter_turn hp.pos

/-- **No prime step of `Δ` below `396156469247999` is a quarter turn**, from the congruences of `LehmerClasses`. -/
theorem no_quarter_turn_lt {p : ℕ} (hp : p.Prime) (hlt : p < 396156469247999) : deltaStep p * deltaStep p ≠ -1 :=
  (lehmer_at_iff_no_quarter_turn hp.pos).1 (RH.LehmerClasses.lehmer_lt_396156469247999 hp hlt)

/-- Deligne's bound and Lehmer's statement at one prime: a finite real rapidity. -/
theorem deligne_lehmer_at_iff_rapidity {p : ℕ} (hp : 0 < p) :
    (|(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ∧ tau p ≠ 0) ↔
      ∃ u : ℝ, |(tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh u := by
  have hq : (0 : ℝ) < (p : ℝ) ^ 11 := by positivity
  rw [← RH.PhaseIndependence.Shtuka.sqrt_pow_eleven, ← band_ne_zero_iff_rapidity hq, band_iff_abs_le hq.le]
  exact and_congr_right fun _ => by rw [Ne, Ne, Int.cast_eq_zero]

/-- **Deligne's bound and Lehmer's statement together**: at every prime `|τ(p)| = 2 p^{11/2} / cosh u` for a real `u`. -/
theorem deligne_lehmer_iff_rapidity :
    (DeligneBound ∧ LehmerTau) ↔
      ∀ p : ℕ, p.Prime → ∃ u : ℝ, |(tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh u := by
  constructor
  · rintro ⟨hD, hL⟩ p hp
    exact (deligne_lehmer_at_iff_rapidity hp.pos).1 ⟨hD p hp, hL p hp⟩
  · intro h
    exact ⟨fun p hp => ((deligne_lehmer_at_iff_rapidity hp.pos).2 (h p hp)).1,
      fun p hp => ((deligne_lehmer_at_iff_rapidity hp.pos).2 (h p hp)).2⟩

/-! ## 5. The energy above the vacuum -/

/-- **`691` divides the vacuum's value less the value of `Δ`**, at every prime: Ramanujan's congruence. -/
theorem dvd_step_energy {p : ℕ} (hp : p.Prime) : (691 : ℤ) ∣ ((p : ℤ) ^ 11 + 1) - tau p := by
  have h := RH.EtaExpansion.hram p hp
  have e : ((p : ℤ) ^ 11 + 1) - tau p = 1 + (p : ℤ) ^ 11 - tau p := by ring
  rw [e]
  exact h

/-- At the quarter turn the energy of a step above the vacuum is `q + 1`, the centre of the window. -/
theorem centre_energy (q : ℝ) : LadderGap.rotEnergy q (Real.pi / 2) = q + 1 := by
  simp [LadderGap.rotEnergy]

/-! ## 6. The centre on the critical line -/

/-- **On the line the boost of `q^ρ + q^{1−ρ}` is at the centre exactly when `cos (t log q) = 0`.** -/
theorem boost_line_eq_neg_one_iff {q : ℕ} (hq : 0 < q) (t : ℝ) :
    boost (heckePair q ((1 / 2 : ℂ) + t * Complex.I)).re q = -1 ↔ Real.cos (t * Real.log q) = 0 := by
  rw [boost_heckePair_line hq]
  have h := Real.sin_sq_add_cos_sq (t * Real.log q)
  constructor
  · intro h1
    have h2 : Real.cos (t * Real.log q) ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).1 h2
  · intro h1
    rw [h1] at h
    have h2 : Real.sin (t * Real.log q) ^ 2 = 1 := by simpa using h
    linarith

/-- The same as a condition on the time: `t log q` is an odd multiple of `π/2`. -/
theorem boost_line_eq_neg_one_iff' {q : ℕ} (hq : 0 < q) (t : ℝ) :
    boost (heckePair q ((1 / 2 : ℂ) + t * Complex.I)).re q = -1 ↔ ∃ k : ℤ, t * Real.log q = (2 * k + 1) * Real.pi / 2 := by
  rw [boost_line_eq_neg_one_iff hq, Real.cos_eq_zero_iff]

/-! ## 7. The lattice's bench -/

/-- The bench of a mode of the linear lattice is a quarter turn at the time `t` exactly when `Re α = 0` there. -/
theorem bench_quarter_turn_iff {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q) (t : ℝ) :
    modeBench ω a b p q t * modeBench ω a b p q t = -1 ↔ (al ω a b p q t).re = 0 := by
  rw [sq_eq_neg_one_iff_trace (det_modeBench hω H t), trace_modeBench hω t]
  constructor <;> intro h <;> linarith

end RH.PictureJoins.LehmerTurn

#print axioms RH.PictureJoins.LehmerTurn.boost_eq_neg_one_iff
#print axioms RH.PictureJoins.LehmerTurn.sq_eq_neg_one_iff_trace
#print axioms RH.PictureJoins.LehmerTurn.band_ne_zero_iff_rapidity
#print axioms RH.PictureJoins.LehmerTurn.band_ne_zero_iff_wick
#print axioms RH.PictureJoins.LehmerTurn.lehmerTau_iff_boost
#print axioms RH.PictureJoins.LehmerTurn.lehmerTau_iff_no_quarter_turn
#print axioms RH.PictureJoins.LehmerTurn.no_quarter_turn_lt
#print axioms RH.PictureJoins.LehmerTurn.deligne_lehmer_iff_rapidity
#print axioms RH.PictureJoins.LehmerTurn.dvd_step_energy
#print axioms RH.PictureJoins.LehmerTurn.centre_energy
#print axioms RH.PictureJoins.LehmerTurn.boost_line_eq_neg_one_iff
#print axioms RH.PictureJoins.LehmerTurn.boost_line_eq_neg_one_iff'
#print axioms RH.PictureJoins.LehmerTurn.bench_quarter_turn_iff
