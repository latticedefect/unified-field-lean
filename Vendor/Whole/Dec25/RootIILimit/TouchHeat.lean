import Vendor.Whole.Dec25.RootIILimit.HeatHecke
import Vendor.Whole.Dec24.GravityLaw.CoverPlanck
import Vendor.Whole.Dec25.WaveDoors.Band
import Vendor.Whole.Nov20.GoldenRungs.GoldenRungs

/-!
# One touch at a prime: the extreme flip of the long waves, the vacuum's Hecke value and the trivial bound of the waves are one number

For a real Hecke value `l` at `q`: `boost l q = l²/(4q) − 1`. At a prime `p` one touch is the time `2 · touch (p + 1) = log p`. The modes below are those of `Mode` (`SpeedFree.lean`): each is in its lowest state at the time `0`,
when the touch starts.

**Two uses of the word heat.** In `BoundGivesHeat.lean` and `HeatStep.lean` the heat of a zero is `sinh²` of the real part of `(ρ − ½) log q`; that is the sense in which a boost is called heat here. In this namespace
`heat` is another quantity, the frequency times the number of flips (`heat_eq_occ`), and it is small for the long waves (`heat_le_long`). What the lattice is compared with below is its number of FLIPS, `occ`, not `Heat.heat`.

## The theorems

* **`boost_heckePair`**: for a natural `q ≥ 1` and complex `ρ`, `boost ‖q^ρ + q^{1−ρ}‖ q = sinh²((Re ρ − ½) log q) − sin²(Im ρ · log q)`. This is why it is called the boost. `boost_heckePair_real`: for a real exponent it is
  `sinh²((ρ − ½) log q)`; `boost_heckePair_line`: on the line `ρ = ½ + it` it is `−sin²(t log q)`. `boost_cosh`, `boost_cos`: the same for `2√q cosh x` and `2√q cos θ`.
  **The name**: `RH.GoldenRungs.boost ρ x` (and the same definition `RH.PrimeLayer.boost`, `DecayCone.lean`) is the rapidity `(Re ρ − ½) log x` of an exponent. The `boost` here is a function of the Hecke value, and for a
  real exponent it is `sinh²` of that rapidity (`boost_rapidity`).
* `band_iff_boost`: `l² ≤ 4q ↔ boost l q ≤ 0`. **`rp_iff_no_boost`**: `RamanujanPetersson` holds exactly when every odd Hecke wave has `boost (Re λ_p) p ≤ 0` at every prime.
* `vacuum_value`: the constant has the value `p + 1` under the sum over the covers of degree `p`. **`boost_vacuum`**: `boost (p + 1) p = sinh²(½ log p) = (p − 1)²/(4p)`.
* **`wave_boost_le`**: every odd Hecke wave has `boost (Re λ_p) p ≤ sinh²(½ log p)`.
* **`touch_flips_le`, `touch_flips_ge`, `touch_flips_isLUB`**: over one touch no mode of the linear Gowdy lattice has more than `sinh²(½ log p)` flips, a mode of frequency `ω` has at least that less `ω² log p sinh (log p)`,
  and `sinh²(½ log p)` is the least upper bound over the frequencies.
* **`touch_heat`**: at a prime `p`, side by side: (a) the least upper bound of the flips over one touch is `boost (p + 1) p`; (b) every odd Hecke wave has `boost (Re λ_p) p ≤ boost (p + 1) p`; (c) `RamanujanPetersson` is that
  every wave's boost is at most zero at every prime, and is that every Hecke value is `p^ρ + p^{1−ρ}` with `ρ` on the line.
* **`touch_cover`**: on the table's own lattice, the evolution of the theory `(p L, p ħ)`, the one on the cover of degree `p`, is the evolution of `(L, ħ)` read one touch later.

## How thin each is

`rp_iff_no_boost` is the definition of `RamanujanPetersson` rewritten, and `wave_boost_le` is `HeckeWave.lam_le` rewritten. `boost_cosh`, `boost_cos`, `boost_vacuum` are algebra; `boost_heckePair` is `normSq_heckePair` rewritten,
`vacuum_value` is `cover_count` at `k = 1`.
The three theorems on the flips are those of `HeatHecke.lean` at the time `log p`, by `touch_time`; `touch_cover` is `flow_degree` at `N = p`, by `touch_time`. **The content is three existing theorems (`lam_le`, `rp_iff_line`,
`touch_time`) and one new estimate (`occ_isLUB`) placed side by side at one number**, in the manner of `HeckeThree.lean`. Clauses (a), (b) and (c) share only the function `boost` and the number `p`; clause (c) is about all primes
and does not depend on the `p` of (a) and (b). The estimates are not empty: for a prime `p` the number is positive (`boost_vacuum_pos`), so the bound in (b) is weaker than the one in (c); odd Hecke waves exist (`exists_heckeWave`, `WaveCoeff.lean`), so (b) and (c) are about something. Clause (a) uses nothing about primes: `touch_flips_isLUB` holds for every real
`p > 1`, and its agreement with the vacuum's boost is `(p + 1)² − 4p = (p − 1)²` at the time `log p`. `rp_iff_no_boost` is an instance of `RH.WaveDoors.rp_iff_shape`, and the second half of clause (c) is `rp_iff_line` word for word.

## What is words

* That the boost of a wave's Hecke value is its heat, in the sense of `BoundGivesHeat.lean` (not `Heat.heat`). It is the function of `(ρ − ½) log p` that `BoundGivesHeat.lean` calls heat on a zero, less the squared turn.
* That a mode of the linear lattice and a Hecke wave of the table have to do with each other. They are compared through one number only, `sinh²` of the Wick distance `½ log p`. A mode is a solution of an ordinary differential
  equation; a Hecke wave is a function on the upper half-plane. `touch_cover` is about the interacting lattice and says nothing about flips.

## The open link

It is the one named in the docstring of `HoleLattice.lean`: that the map from one generation to the next acts on the wave at one point of space by the Hecke operator at `p`. Nothing here derives a Hecke operator from the lattice.
With that link one would expect the flips gained in one touch by a state made of Hecke waves to be the boost of its Hecke value where that is positive, and none where it is not: none for every wave exactly under
Ramanujan–Petersson. (The boost itself is then `−sin²` of a turn, at most zero and not always zero.) That is an expectation, not a theorem.

The other open input of the waves, `WaveZerosOnLine` (`WaveRamanujan/Zeros.lean`), is the same sentence for the zeros of each wave's `L`-function: they have no real part off the centre line. It is only cited here.

The same number elsewhere in the tree, read by the main session and cited only: `RH.HoleComplexTime.prime_ratio` (`Vendor/Whole/Dec25/HoleComplexTime/ComplexTime.lean`: for the hole of a prime `q` the ratio of its turn to its
heat is `1/sinh η`, `η = ½ log q`) and `rp_iff_circle` (`TwoHorizons.lean`: Ramanujan–Petersson as all the waves' horizon points on the unit circle).

**Not claimed**: `RamanujanPetersson`, or any bound on a Hecke value better than `p + 1`; that the lattice has a Hecke operator; anything about the flips of the interacting lattice. No input of Root I or Root II is discharged.

Used by name: `occ_le_sinh`, `occ_ge_sinh`, `occ_isLUB` (`HeatHecke.lean`); `Mode` (`SpeedFree.lean`); `occ` (`HeatMode.lean`); `touch` (`TouchStep.lean`); `touch_time`, `rp_iff_line` (`HoleLattice.lean`); `coverOp`,
`coverSum_one`, `cover_count` (`CoverSum.lean`); `HeckeWave.lam_le` (`WaveCoeff.lean`); `RamanujanPetersson` (`WaveRamanujan/Door.lean`); `Band`, `rp_iff_band` (`WaveDoors/Band.lean`); `heckePair`, `normSq_heckePair` (`BoundGivesHeat.lean`);
`tree_on_line` (`Thm_RH_WalkAngle_tree_on_line.lean`); `sinh_half_log` (`WickAngle.lean`); `RH.GoldenRungs.boost` (`GoldenRungs.lean`); `IsLatticeFlow` (`Root/Wave.lean`); `flow_degree` (`CoverPlanck.lean`).
New: the statements above.
-/

set_option autoImplicit false

-- `Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean` makes these two global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open RH.GravityLaw.RootIILimit.Free RH.TouchStep RH.BilliardBound
open RH.GravityLaw.HoleLattice (touch_time rp_iff_line coverOp coverSum_one cover_count)
open RH.GravityLaw.WaveRamanujan (RamanujanPetersson)
open RH.BoundGivesHeat (heckePair normSq_heckePair)

/-! ## 1. The boost of a real Hecke value -/

/-- **The boost of the real Hecke value `l` at `q`**: `l²/(4q) − 1`. For `l = q^ρ + q^{1−ρ}` with a real `ρ` it is `sinh²((ρ − ½) log q)` (`boost_heckePair_real`), on the critical line it is `−sin²` of the turn
(`boost_heckePair_line`). It is not the rapidity `RH.GoldenRungs.boost`; see `boost_rapidity`. -/
def boost (l q : ℝ) : ℝ := l ^ 2 / (4 * q) - 1

theorem boost_abs (l q : ℝ) : boost |l| q = boost l q := by rw [boost, boost, sq_abs]

/-- Outside the band: the value `2√q cosh x` has the boost `sinh² x`. -/
theorem boost_cosh {q : ℝ} (hq : 0 < q) (x : ℝ) : boost (2 * √q * Real.cosh x) q = Real.sinh x ^ 2 := by
  rw [boost, mul_pow, mul_pow, Real.sq_sqrt hq.le, Real.cosh_sq]
  field_simp
  ring

/-- Inside the band: the value `2√q cos θ` has the boost `−sin² θ`. -/
theorem boost_cos {q : ℝ} (hq : 0 < q) (θ : ℝ) : boost (2 * √q * Real.cos θ) q = -(Real.sin θ ^ 2) := by
  rw [boost, mul_pow, mul_pow, Real.sq_sqrt hq.le, Real.cos_sq']
  field_simp
  ring

/-- **Heat (in the sense of `BoundGivesHeat.lean`) less turn**: the boost of the modulus of `q^ρ + q^{1−ρ}` is `sinh²((Re ρ − ½) log q) − sin²(Im ρ · log q)`, for every complex `ρ`. -/
theorem boost_heckePair {q : ℕ} (hq : 0 < q) (ρ : ℂ) :
    boost ‖heckePair q ρ‖ q = Real.sinh ((ρ.re - 1 / 2) * Real.log q) ^ 2 - Real.sin (ρ.im * Real.log q) ^ 2 := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [boost, ← Complex.normSq_eq_norm_sq, normSq_heckePair hq, Real.cos_sq']
  field_simp
  ring

/-- **For a real exponent the boost of the Hecke value `q^ρ + q^{1−ρ}` is `sinh²((ρ − ½) log q)`.** -/
theorem boost_heckePair_real {q : ℕ} (hq : 0 < q) (ρ : ℝ) : boost (heckePair q (ρ : ℂ)).re q = Real.sinh ((ρ - 1 / 2) * Real.log q) ^ 2 := by
  have e : heckePair q (ρ : ℂ) = (((q : ℝ) ^ ρ + (q : ℝ) ^ (1 - ρ) : ℝ) : ℂ) := by
    rw [heckePair, Complex.ofReal_add, Complex.ofReal_cpow (Nat.cast_nonneg q), Complex.ofReal_cpow (Nat.cast_nonneg q)]
    push_cast
    rfl
  have h := boost_heckePair hq (ρ : ℂ)
  rw [e, Complex.norm_real, Real.norm_eq_abs, boost_abs] at h
  rw [e, Complex.ofReal_re, h]
  simp

/-- The same with the tree's rapidity `RH.GoldenRungs.boost ρ q = (Re ρ − ½) log q`: the boost of the Hecke value is `sinh²` of it. -/
theorem boost_rapidity {q : ℕ} (hq : 0 < q) (ρ : ℝ) : boost (heckePair q (ρ : ℂ)).re q = Real.sinh (RH.GoldenRungs.boost (ρ : ℂ) q) ^ 2 :=
  boost_heckePair_real hq ρ

/-- **On the critical line the boost is `−sin²(t log q)`**: no `sinh` part, only a turn. -/
theorem boost_heckePair_line {q : ℕ} (hq : 0 < q) (t : ℝ) : boost (heckePair q ((1 / 2 : ℂ) + t * Complex.I)).re q = -(Real.sin (t * Real.log q) ^ 2) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have e := RH.WalkAngle.tree_on_line q hq0 (t := t)
  rw [Complex.ofReal_natCast] at e
  rw [heckePair, e, Complex.ofReal_re, boost_cos hq0]

/-- The Ramanujan band is `boost ≤ 0`. -/
theorem band_iff_boost {l q : ℝ} (hq : 0 < q) : RH.WaveDoors.Band l q ↔ boost l q ≤ 0 := by
  rw [RH.WaveDoors.Band, boost, sub_nonpos, div_le_one (by positivity)]

/-- **Ramanujan–Petersson is that no odd Hecke wave has a positive boost at any prime.** The definition, rewritten. -/
theorem rp_iff_no_boost : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → boost (lam p).re p ≤ 0 :=
  RH.WaveDoors.rp_iff_band.trans <| forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hp => band_iff_boost (Nat.cast_pos.2 hp.pos)

/-! ## 2. The vacuum and the trivial bound -/

/-- **The value of the vacuum**: the sum of the constant over the covers of degree `p` is `p + 1`. `cover_count` at the degree `p`; a Hecke wave has `λ_p` in the same place (`wave_coverOp`). -/
theorem vacuum_value (p : ℕ) (z : ℂ) : coverOp p (fun _ => 1) z = ((p : ℝ) + 1 : ℝ) := by
  rw [← coverSum_one, cover_count]
  simp [Finset.sum_range_succ, add_comm]

/-- **The boost of the vacuum's value** is `sinh²` of the Wick distance `½ log p`, and is `(p − 1)²/(4p)`. -/
theorem boost_vacuum {p : ℝ} (hp : 0 < p) : boost (p + 1) p = Real.sinh (Real.log p / 2) ^ 2 ∧ boost (p + 1) p = (p - 1) ^ 2 / (4 * p) := by
  have e : boost (p + 1) p = (p - 1) ^ 2 / (4 * p) := by rw [boost]; field_simp; ring
  refine ⟨?_, e⟩
  rw [e, WickAngle.sinh_half_log hp, div_pow, mul_pow, Real.sq_sqrt hp.le]
  norm_num

theorem boost_vacuum_pos {p : ℝ} (hp : 1 < p) : 0 < boost (p + 1) p := by
  rw [(boost_vacuum (by linarith)).2]
  have : 0 < p - 1 := by linarith
  positivity

/-- **Hecke's trivial bound as a bound on the boost**: every odd Hecke wave has `boost (Re λ_p) p ≤ sinh²(½ log p)`, the boost of the vacuum's value. `HeckeWave.lam_le`, rewritten. -/
theorem wave_boost_le {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) : boost (lam p).re p ≤ Real.sinh (Real.log p / 2) ^ 2 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have h1 : |(lam p).re| ≤ (p : ℝ) + 1 := (Complex.abs_re_le_norm _).trans (h.lam_le hp)
  rw [← (boost_vacuum hp0).1, ← boost_abs, boost, boost]
  gcongr

/-! ## 3. The flips over one touch -/

section touch

variable {ω : ℝ} (hω : 0 < ω) {a b u v : ℝ → ℝ} (H : Mode ω a b u v) {p : ℝ} (hp : 1 < p)
include hω H hp

/-- **Over one touch no mode flips more than `sinh²(½ log p)`**, the mode being in its lowest state when the touch starts. -/
theorem touch_flips_le : occ ω a b u v (2 * touch (p + 1)) ≤ Real.sinh (Real.log p / 2) ^ 2 := by
  rw [touch_time hp]
  exact occ_le_sinh hω H (Real.log_nonneg hp.le)

/-- **And a long wave comes close to it**: the difference is at most `ω² log p sinh (log p)`. -/
theorem touch_flips_ge : Real.sinh (Real.log p / 2) ^ 2 - ω ^ 2 * Real.log p * Real.sinh (Real.log p) ≤ occ ω a b u v (2 * touch (p + 1)) := by
  rw [touch_time hp]
  exact occ_ge_sinh hω H (Real.log_nonneg hp.le)

end touch

/-- **The least upper bound of the flips over one touch, over all the frequencies, is the boost of the vacuum's value.** -/
theorem touch_flips_isLUB {p : ℝ} (hp : 1 < p) :
    IsLUB {N | ∃ ω a b u v, 0 < ω ∧ Mode ω a b u v ∧ occ ω a b u v (2 * touch (p + 1)) = N} (boost (p + 1) p) := by
  rw [(boost_vacuum (by linarith)).1, touch_time hp]
  exact occ_isLUB (Real.log_nonneg hp.le)

/-! ## 4. Side by side -/

/-- **One touch at a prime `p`.** (a) The least upper bound of the flips of the modes of the linear lattice over one touch is the boost of the vacuum's value `p + 1`. (b) No odd Hecke wave has a larger boost at `p`.
(c) Ramanujan–Petersson is that every wave's boost is at most zero at every prime, and is that every Hecke value is `q^ρ + q^{1−ρ}` with `ρ` on the critical line. The clauses share the function `boost`; no clause is deduced
from another, and none proves `RamanujanPetersson`. Clause (a) is `occ_isLUB` of `HeatHecke.lean` at the time `log p`; (b) is `HeckeWave.lam_le` rewritten; (c) is the definition rewritten and then `rp_iff_line` word for word. -/
theorem touch_heat {p : ℕ} (hp : p.Prime) :
    IsLUB {N | ∃ ω a b u v, 0 < ω ∧ Mode ω a b u v ∧ occ ω a b u v (2 * touch ((p : ℝ) + 1)) = N} (boost ((p : ℝ) + 1) p) ∧
    (∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → boost (lam p).re p ≤ boost ((p : ℝ) + 1) p) ∧
    (RamanujanPetersson ↔ ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ q : ℕ, q.Prime → boost (lam q).re q ≤ 0) ∧
    (RamanujanPetersson ↔ ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ q : ℕ, q.Prime → ∃ t : ℝ,
      lam q = ((q : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) + ((q : ℝ) : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I))) := by
  refine ⟨touch_flips_isLUB (by exact_mod_cast hp.one_lt), fun ψ s lam h => ?_, rp_iff_no_boost, rp_iff_line⟩
  rw [(boost_vacuum (Nat.cast_pos.2 hp.pos)).1]
  exact wave_boost_le h hp

/-! ## 5. The table's own lattice -/

open RH.GravityLaw.ManyPoints RH.GravityLaw.Root in
/-- **On the table's own lattice the cover of degree `p` is one touch later**: if `V` is the evolution of the theory `(L, ħ)`, then `V` read `2 · touch (p + 1)` later is the evolution of `(p L, p ħ)`. `flow_degree` at `N = p`. -/
theorem touch_cover {κ : Type*} {T : WaveSystem κ} {ħ L : ℝ} (h : 0 < ħ) (hL : 0 < L) {p : ℕ} (hp : p.Prime) {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : IsLatticeFlow T L (gCl ħ) (cCl ħ) n V) :
    IsLatticeFlow T (p * L) (gCl (p * ħ)) (cCl (p * ħ)) n fun τ σ => V (τ + 2 * touch ((p : ℝ) + 1)) (σ + 2 * touch ((p : ℝ) + 1)) := by
  rw [touch_time (by exact_mod_cast hp.one_lt)]
  exact RH.GravityLaw.CoverPlanck.flow_degree h hL hp.pos hV

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.boost_cosh
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_cos
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_heckePair
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_heckePair_real
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_rapidity
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_heckePair_line
#print axioms RH.GravityLaw.RootIILimit.Heat.band_iff_boost
#print axioms RH.GravityLaw.RootIILimit.Heat.rp_iff_no_boost
#print axioms RH.GravityLaw.RootIILimit.Heat.vacuum_value
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_vacuum
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_vacuum_pos
#print axioms RH.GravityLaw.RootIILimit.Heat.wave_boost_le
#print axioms RH.GravityLaw.RootIILimit.Heat.touch_flips_le
#print axioms RH.GravityLaw.RootIILimit.Heat.touch_flips_ge
#print axioms RH.GravityLaw.RootIILimit.Heat.touch_flips_isLUB
#print axioms RH.GravityLaw.RootIILimit.Heat.touch_heat
#print axioms RH.GravityLaw.RootIILimit.Heat.touch_cover
