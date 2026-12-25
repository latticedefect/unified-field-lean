import Vendor.Whole.Dec25.WaveDoors.Band
import Vendor.Whole.Dec25.HurwitzWalk.LocalRH

/-!
# WaveDoors, J1b: the waves (weight 0, `q = p`) and the Hurwitz walk (weight `n + 2`, `q = p^{n+1}`) are one band

**Used by name.** From `Band.lean` (this folder): `Band`, `band_iff_abs`, `band_iff_angle`, `band_iff_no_two_horizons`,
`rp_iff_band`, `rp_iff_shape`, `prime_pos`, `prime_one_lt`. From `Vendor/Whole/Dec25/HurwitzWalk/`: `RamanujanAtTwo`,
`ramanujanAtTwo_iff_sq` (`Shapes.lean`), `roots_norm_iff` (`Shapes.lean`), `local_rh_iff_sq'` (`LocalRH.lean`),
`ramanujanAtTwo_six_three`, `ramanujanAtTwo_eight_three`, `ramanujanAtTwo_fourteen_three`,
`ramanujanAtTwo_of_invDim_eq_zero` (`Ramanujan.lean`), `eigenval_ofReal_re` (`Unitary.lean`).
`RH.PhotonRenorm.heckePoly`. `RH.GravityLaw.WaveRamanujan.RamanujanPetersson`, `RH.BilliardBound.HeckeWave`.

**New.**
* `band_iff_roots` (abstract `(λ, q)`, `q > 0`): every root of `z² − λz + q` has modulus `√q`.
* `band_pow_iff_local_rh` (abstract `λ`, `q = p^{m+1}`): every zero of the normalized local factor
  `1 − (λ/p^{m/2}) p^{−s} + p·p^{−2s}` is on `Re s = ½`. The waves are `m = 0`, the walk at spin `n/2` is `m = n`.
* `ramanujanAtTwo_iff_band`: the walk's statement is `Band (Re λ_a(p)) (p^{n+1})` on every invariant eigenvector;
  `ramanujanAtTwo_iff_shape`: so every shape of the band at `q = p^{n+1}` is `RamanujanAtTwo n p` (the walk's
  `ramanujanAtTwo_iff_angle`, `_roots`, `_local_rh`, `_no_two_horizons` are its instances, re-derived here as
  `ramanujanAtTwo_iff_angle_of_band`, ...).
* `rp_iff_roots`, `rp_iff_local_rh` (new shapes for the waves: Frobenius roots of modulus `√p`; local zeros on `Re s = ½`).
* **`bandPairs`** and **`both_inputs_iff_no_two_horizons`**: the set of pairs `(λ, q)` made of `(Re λ_p, p)` for every odd
  Hecke wave and prime, and `(Re λ_a(p), p^{n+1})` for every spin `n ≥ 1`, odd prime and invariant eigenvector of the walk.
  `RamanujanPetersson ∧ (∀ n ≥ 1, ∀ odd prime p, RamanujanAtTwo n p)` holds exactly when no pair's hole has two real horizons:
  the waves of weight 0 and the level-2 forms of every weight `n + 2 ≥ 3`, one statement.
* `walk_pairs_proved`: the pairs of the walk at `p = 3` for spins 3, 4, 7 (weights 8, 10, 16), and every pair of the
  vacuous spins, have no two horizons, with nothing assumed.

The exclusions are not cosmetic: at spin 0 the walk's eigenvalue is the photon `p + 1`, outside the band
(`RH.HurwitzWalk.not_ramanujanAtTwo_zero`), so `n ≥ 1` is needed; `p = 2` is the ramified prime, left out as in
`RH.HurwitzWalk.deligne_at_two_gives_all`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.WaveDoors

open RH.HeckeHoles RH.BilliardBound RH.GravityLaw.WaveRamanujan RH.HurwitzWalk RH.EichlerHurwitz RH.EichlerLink

/-- **The Frobenius roots**: for `q > 0`, `λ² ≤ 4q` iff every complex root of `z² − λz + q` has modulus `√q`
(`RH.HurwitzWalk.roots_norm_iff`). -/
theorem band_iff_roots {l q : ℝ} (hq : 0 < q) :
    Band l q ↔ ∀ z : ℂ, z ^ 2 - (l : ℂ) * z + (q : ℂ) = 0 → ‖z‖ = Real.sqrt q :=
  (roots_norm_iff l q hq).symm

/-- **The local Riemann hypothesis at `q = p^{m+1}`**: `λ² ≤ 4p^{m+1}` iff every zero of the normalized local factor
`1 − (λ/√p^m) p^{−s} + p·p^{−2s}` is on `Re s = ½` (`RH.HurwitzWalk.local_rh_iff_sq'`). -/
theorem band_pow_iff_local_rh {l : ℝ} {p : ℕ} (hp : 1 < p) (m : ℕ) :
    Band l ((p : ℝ) ^ (m + 1)) ↔
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly (l / Real.sqrt p ^ m) p s = 0 → s.re = 1 / 2 := by
  rw [local_rh_iff_sq' hp, Band]
  have hs : 0 < Real.sqrt p ^ m := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast (zero_lt_one.trans hp))) m
  have hs2 : (Real.sqrt p ^ m) ^ 2 = (p : ℝ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [div_pow, div_le_iff₀ (by positivity), hs2]
  have e : (4 : ℝ) * p * p ^ m = 4 * p ^ (m + 1) := by ring
  constructor <;> intro h <;> linarith

/-- At `m = 0`: the band at `q = p` is the local Riemann hypothesis of `1 − λ p^{−s} + p·p^{−2s}`. -/
theorem band_iff_local_rh {l : ℝ} {p : ℕ} (hp : 1 < p) :
    Band l p ↔ ∀ s : ℂ, RH.PhotonRenorm.heckePoly l p s = 0 → s.re = 1 / 2 := by
  have h := band_pow_iff_local_rh (l := l) hp 0
  simp only [pow_zero, zero_add, pow_one, div_one] at h
  exact h

/-! ## The waves: two new shapes -/

/-- **New for the waves: the Frobenius roots.** `RamanujanPetersson` holds exactly when at every wave and prime both roots of
`z² − (Re λ_p) z + p` have modulus `√p`. -/
theorem rp_iff_roots : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ∀ z : ℂ, z ^ 2 - (((lam p).re : ℝ) : ℂ) * z + (((p : ℕ) : ℝ) : ℂ) = 0 → ‖z‖ = Real.sqrt p :=
  rp_iff_shape (fun l q => ∀ z : ℂ, z ^ 2 - (l : ℂ) * z + (q : ℂ) = 0 → ‖z‖ = Real.sqrt q)
    fun _ _ hp => band_iff_roots (prime_pos hp)

/-- **New for the waves: the local Riemann hypothesis.** `RamanujanPetersson` holds exactly when at every wave and prime
every zero of `1 − (Re λ_p) p^{−s} + p·p^{−2s}` lies on `Re s = ½`. -/
theorem rp_iff_local_rh : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ∀ w : ℂ, RH.PhotonRenorm.heckePoly (lam p).re p w = 0 → w.re = 1 / 2 := by
  rw [rp_iff_band]
  exact forall_congr' fun ψ => forall_congr' fun s => forall_congr' fun lam => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun hp => band_iff_local_rh hp.one_lt

/-! ## The walk is the instance `q = p^{n+1}` -/

/-- `RamanujanAtTwo n p` is the band `(Re λ_a(p), p^{n+1})` on every invariant eigenvector. -/
theorem ramanujanAtTwo_iff_band (n p : ℕ) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 → Band (eigenval n a p).re ((p : ℝ) ^ (n + 1)) :=
  ramanujanAtTwo_iff_sq n p

/-- Any shape of the band at `q = p^{n+1}` is `RamanujanAtTwo n p`. -/
theorem ramanujanAtTwo_iff_shape (S : ℝ → ℝ → Prop) {n p : ℕ}
    (hS : ∀ l : ℝ, (Band l ((p : ℝ) ^ (n + 1)) ↔ S l ((p : ℝ) ^ (n + 1)))) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 → S (eigenval n a p).re ((p : ℝ) ^ (n + 1)) := by
  rw [ramanujanAtTwo_iff_band]
  exact forall₂_congr fun a _ => hS _

/-- The walk's `ramanujanAtTwo_iff_no_two_horizons`, as the instance of `band_iff_no_two_horizons`. -/
theorem ramanujanAtTwo_iff_no_two_horizons_of_band (n p : ℕ) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta ((eigenval n a p).re / 4) (Real.sqrt ((p : ℝ) ^ (n + 1)) / 2) r₁ = 0 ∧
        kerrDelta ((eigenval n a p).re / 4) (Real.sqrt ((p : ℝ) ^ (n + 1)) / 2) r₂ = 0 :=
  ramanujanAtTwo_iff_shape (fun l q => ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (l / 4) (Real.sqrt q / 2) r₁ = 0 ∧
    kerrDelta (l / 4) (Real.sqrt q / 2) r₂ = 0) fun _ => band_iff_no_two_horizons (by positivity)

/-- The walk's real angle, as the instance of `band_iff_angle` (for `p > 0`). -/
theorem ramanujanAtTwo_iff_angle_of_band (n : ℕ) {p : ℕ} (hp : p.Prime) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      ∃ θ : ℝ, (eigenval n a p).re = 2 * Real.sqrt ((p : ℝ) ^ (n + 1)) * Real.cos θ :=
  ramanujanAtTwo_iff_shape (fun l q => ∃ θ : ℝ, l = 2 * Real.sqrt q * Real.cos θ)
    fun _ => band_iff_angle (pow_pos (prime_pos hp) _)

/-- The walk's Frobenius roots, as the instance of `band_iff_roots`. -/
theorem ramanujanAtTwo_iff_roots_of_band (n : ℕ) {p : ℕ} (hp : p.Prime) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      ∀ z : ℂ, z ^ 2 - (((eigenval n a p).re : ℝ) : ℂ) * z + (((p : ℝ) ^ (n + 1) : ℝ) : ℂ) = 0 →
        ‖z‖ = Real.sqrt ((p : ℝ) ^ (n + 1)) :=
  ramanujanAtTwo_iff_shape (fun l q => ∀ z : ℂ, z ^ 2 - (l : ℂ) * z + (q : ℂ) = 0 → ‖z‖ = Real.sqrt q)
    fun _ => band_iff_roots (pow_pos (prime_pos hp) _)

/-- The walk's local Riemann hypothesis, as the instance `m = n` of `band_pow_iff_local_rh`. -/
theorem ramanujanAtTwo_iff_local_rh_of_band (n : ℕ) {p : ℕ} (hp : p.Prime) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((eigenval n a p).re / Real.sqrt p ^ n) p s = 0 → s.re = 1 / 2 := by
  rw [ramanujanAtTwo_iff_band]
  exact forall₂_congr fun a _ => band_pow_iff_local_rh hp.one_lt n

/-! ## Both open inputs, one statement -/

/-- **The pairs of both families**: `(Re λ_p, p)` for every odd Hecke wave (weight 0) and prime, and
`(Re λ_a(p), p^{n+1})` for every spin `n ≥ 1` (weight `n + 2` on `Γ₀(2)`), odd prime and invariant eigenvector of the
Hurwitz walk. -/
def bandPairs : Set (ℝ × ℝ) :=
  {x | (∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (p : ℕ), HeckeWave ψ s lam ∧ p.Prime ∧ x = ((lam p).re, (p : ℝ))) ∨
    (∃ (n p : ℕ) (a : Idx n), 1 ≤ n ∧ p.Prime ∧ p ≠ 2 ∧ eigenval n a 1 = 1 ∧
      x = ((eigenval n a p).re, (p : ℝ) ^ (n + 1)))}

/-- Every pair has `q > 0`. -/
theorem bandPairs_pos {x : ℝ × ℝ} (hx : x ∈ bandPairs) : 0 < x.2 := by
  rcases hx with ⟨_, _, _, p, -, hp, rfl⟩ | ⟨n, p, _, -, hp, -, -, rfl⟩
  · exact prime_pos hp
  · exact pow_pos (prime_pos hp) _

/-- **Both open inputs are one band**: Ramanujan–Petersson for the odd Hecke waves and Ramanujan for the level-2 forms of
every weight `n + 2 ≥ 3` (as the Hurwitz walk) hold together exactly when every pair is in the band. -/
theorem both_inputs_iff_band :
    (RamanujanPetersson ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → RamanujanAtTwo n p) ↔
      ∀ x ∈ bandPairs, Band x.1 x.2 := by
  constructor
  · rintro ⟨hW, hH⟩ x (⟨ψ, s, lam, p, h, hp, rfl⟩ | ⟨n, p, a, hn, hp, hp2, ha, rfl⟩)
    · exact hW ψ s lam h p hp
    · exact (ramanujanAtTwo_iff_band n p).1 (hH n hn p hp hp2) a ha
  · intro H
    refine ⟨fun ψ s lam h p hp => H _ (Or.inl ⟨ψ, s, lam, p, h, hp, rfl⟩), fun n hn p hp hp2 => ?_⟩
    exact (ramanujanAtTwo_iff_band n p).2 fun a ha => H _ (Or.inr ⟨n, p, a, hn, hp, hp2, ha, rfl⟩)

/-- **Both open inputs, as "no hole has two horizons"**: the waves of weight 0 and the level-2 forms of every weight
`n + 2 ≥ 3` satisfy Ramanujan exactly when no pair `(λ, q)` of either family has a hole `M = λ/4`, `a = √q/2` with two
distinct real horizons. -/
theorem both_inputs_iff_no_two_horizons :
    (RamanujanPetersson ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → RamanujanAtTwo n p) ↔
      ∀ x ∈ bandPairs, ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (x.1 / 4) (Real.sqrt x.2 / 2) r₁ = 0 ∧
        kerrDelta (x.1 / 4) (Real.sqrt x.2 / 2) r₂ = 0 := by
  rw [both_inputs_iff_band]
  exact forall₂_congr fun x hx => band_iff_no_two_horizons (bandPairs_pos hx).le

/-- **The same, as the local Riemann hypothesis of every pair** (in the normalized local factor of each family). -/
theorem both_inputs_iff_local_rh :
    (RamanujanPetersson ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → RamanujanAtTwo n p) ↔
      (∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
        ∀ w : ℂ, RH.PhotonRenorm.heckePoly (lam p).re p w = 0 → w.re = 1 / 2) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a : Idx n, eigenval n a 1 = 1 →
        ∀ w : ℂ, RH.PhotonRenorm.heckePoly ((eigenval n a p).re / Real.sqrt p ^ n) p w = 0 → w.re = 1 / 2) := by
  rw [rp_iff_local_rh]
  refine and_congr Iff.rfl ?_
  exact forall₂_congr fun n _ => forall₃_congr fun p hp _ => ramanujanAtTwo_iff_local_rh_of_band n hp

/-! ## What is proved with nothing assumed -/

/-- **The walk's pairs proved today**: at `p = 3`, spins 3, 4, 7 (weights 8, 10, 16: the newforms `2.8.a.a`, `2.10.a.a`,
`2.16.a.a`), and at every prime for the vacuous spins (`invDim n = 0`), no invariant eigenvalue's hole has two horizons. -/
theorem walk_pairs_proved :
    (∀ n ∈ ({6, 8, 14} : Finset ℕ), ∀ a : Idx n, eigenval n a 1 = 1 → Band (eigenval n a 3).re ((3 : ℝ) ^ (n + 1))) ∧
    (∀ n : ℕ, invDim n = 0 → ∀ p : ℕ, ∀ a : Idx n, eigenval n a 1 = 1 → Band (eigenval n a p).re ((p : ℝ) ^ (n + 1))) := by
  refine ⟨fun n hn => ?_, fun n h p => (ramanujanAtTwo_iff_band n p).1 (ramanujanAtTwo_of_invDim_eq_zero h p)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact_mod_cast (ramanujanAtTwo_iff_band 6 3).1 ramanujanAtTwo_six_three
  · exact_mod_cast (ramanujanAtTwo_iff_band 8 3).1 ramanujanAtTwo_eight_three
  · exact_mod_cast (ramanujanAtTwo_iff_band 14 3).1 ramanujanAtTwo_fourteen_three

end RH.WaveDoors

#print axioms RH.WaveDoors.band_iff_roots
#print axioms RH.WaveDoors.band_pow_iff_local_rh
#print axioms RH.WaveDoors.rp_iff_roots
#print axioms RH.WaveDoors.rp_iff_local_rh
#print axioms RH.WaveDoors.ramanujanAtTwo_iff_no_two_horizons_of_band
#print axioms RH.WaveDoors.ramanujanAtTwo_iff_angle_of_band
#print axioms RH.WaveDoors.ramanujanAtTwo_iff_roots_of_band
#print axioms RH.WaveDoors.ramanujanAtTwo_iff_local_rh_of_band
#print axioms RH.WaveDoors.both_inputs_iff_band
#print axioms RH.WaveDoors.both_inputs_iff_no_two_horizons
#print axioms RH.WaveDoors.both_inputs_iff_local_rh
#print axioms RH.WaveDoors.walk_pairs_proved
