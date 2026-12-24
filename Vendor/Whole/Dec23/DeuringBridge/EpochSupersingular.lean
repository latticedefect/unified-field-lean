import Vendor.Whole.Dec23.DeuringBridge.DeuringFrobenius
import Vendor.Whole.Dec22.HartnollAdelic.FluxCornerSupersingular

/-!
# The Schwarzschild epoch and the flux corner are supersingular over the algebraic closure

`y² = x³ − x` at `p ≡ 3 mod 4` and `y² = x³ + 1` at `p ≡ 2 mod 3` have no nonzero point of order `p` over any field `κ`
algebraic over `𝔽_p`; so the quaternion structures of `DeuringFrobenius` hold with no supersingularity hypothesis.

* `prime_dvd_choose_of_mod_lt`: Lucas at the lowest digit, `m mod p < k mod p ⇒ p ∣ C(m, k)`.
* `half_mod_prime`, `sch_digit`, `flux_digit`: for `2m + 1 = pⁿ`, `n ≥ 1`, `p = 2r + 1`, the lowest digit of `m` is `r`, and
  the lowest digit of `m/2` (at `p ≡ 3 mod 4`) or of `2m/3` (at `p ≡ 2 mod 3`) is larger than `r`.
* `sch_hasse_pow`, `flux_hasse_pow`: the Hasse invariant at every `pⁿ`, `n ≥ 1`, is zero over any field of characteristic `p`.
* `sch_noTorsion_of_finite`, `flux_noTorsion_of_finite`: no `p`-torsion over any finite field of characteristic `p`.
* `noTorsion_of_finiteSubfields`: for a curve over `𝔽_p` and `κ` algebraic over `𝔽_p`, no `p`-torsion over every finite
  field of characteristic `p` gives none over `κ`: a point `(x, y)` lives over the finite field `𝔽_p(x, y)`.
* `schCurve_supersingular`, `fluxE_supersingular`: the two curves over `κ`.
* `schwarzschild_quaternion_algClosed`, `flux_quaternion_algClosed`: `schwarzschild_quaternion_of_flt` and
  `flux_quaternion_of_flt` without the supersingularity hypothesis.

Why it is here: it discharges the hypothesis `hss` of the two quaternion structures, so BKL's Schwarzschild epoch and the
flux corner at their supersingular primes are the record's algebras `(−1, −p)` and `(−3, −p)` from the FLT inputs alone.
-/

set_option autoImplicit false

namespace RH.OggShtuka

open WeierstrassCurve

/-! ## 1. The lowest digit -/

/-- **Lucas at the lowest digit**: if `m mod p < k mod p` then `p ∣ C(m, k)`. -/
theorem prime_dvd_choose_of_mod_lt {p : ℕ} [Fact p.Prime] {m k : ℕ} (h : m % p < k % p) : p ∣ m.choose k := by
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := k)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at this
  exact Nat.modEq_zero_iff_dvd.1 this

/-- **The lowest digit of `(pⁿ − 1)/2`**: for `p = 2r + 1` and `2m + 1 = pⁿ`, `n ≥ 1`, `m mod p = r`. -/
theorem half_mod_prime {p r m n : ℕ} (hp : p = 2 * r + 1) (hn : 1 ≤ n) (hm : 2 * m + 1 = p ^ n) : m % p = r := by
  obtain ⟨s, hs⟩ : Odd (p ^ (n - 1)) := (show Odd p from ⟨r, hp⟩).pow
  have hpn : p ^ n = p * p ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpn, hs] at hm
  obtain ⟨t, ht⟩ : ∃ t, t = p * s := ⟨_, rfl⟩
  have h2 : 2 * m + 1 = 2 * t + p := by rw [hm, ht]; ring
  have hmt : m = r + p * s := by omega
  rw [hmt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **The Schwarzschild digit**: for `p ≡ 3 mod 4`, `p = 2r + 1`, `m = 2k` and `m mod p = r`, `r < k mod p`. -/
theorem sch_digit {p r m k : ℕ} (hp4 : p % 4 = 3) (hp : p = 2 * r + 1) (hmk : m = 2 * k) (hm : m % p = r) :
    r < k % p := by
  have hp0 : 0 < p := by omega
  have hs := Nat.mod_lt k hp0
  have h1 := Nat.mul_mod 2 k p
  rw [Nat.mod_eq_of_lt (show 2 < p by omega), ← hmk, hm] at h1
  obtain ⟨s, hsk⟩ : ∃ s, s = k % p := ⟨_, rfl⟩
  rw [← hsk] at h1 hs ⊢
  have hd := Nat.div_add_mod (2 * s) p
  have hc : 2 * s / p < 2 := (Nat.div_lt_iff_lt_mul hp0).2 (by omega)
  obtain ⟨c, hcd⟩ : ∃ c, c = 2 * s / p := ⟨_, rfl⟩
  rw [← hcd] at hd hc
  interval_cases c <;> omega

/-- **The flux digit**: for `p ≡ 2 mod 3`, `p = 2r + 1`, `3j = 2m` and `m mod p = r`, `r < j mod p`. -/
theorem flux_digit {p r m j : ℕ} (hp3 : p % 3 = 2) (hp : p = 2 * r + 1) (hmj : 3 * j = 2 * m) (hm : m % p = r) :
    r < j % p := by
  have hp0 : 0 < p := by omega
  have hs := Nat.mod_lt j hp0
  have h1 := Nat.mul_mod 3 j p
  have h2 := Nat.mul_mod 2 m p
  rw [Nat.mod_eq_of_lt (show 3 < p by omega), hmj] at h1
  rw [Nat.mod_eq_of_lt (show 2 < p by omega), hm, Nat.mod_eq_of_lt (show 2 * r < p by omega)] at h2
  obtain ⟨s, hsj⟩ : ∃ s, s = j % p := ⟨_, rfl⟩
  rw [← hsj] at h1 hs ⊢
  have hd := Nat.div_add_mod (3 * s) p
  have hc : 3 * s / p < 3 := (Nat.div_lt_iff_lt_mul hp0).2 (by omega)
  obtain ⟨c, hcd⟩ : ∃ c, c = 3 * s / p := ⟨_, rfl⟩
  rw [← hcd] at hd hc
  interval_cases c <;> omega

/-! ## 2. The Hasse invariant at every power of `p` -/

/-- **`y² = x³ − x` at `pⁿ`**: over a field of characteristic `p ≡ 3 mod 4`, its Hasse invariant at `pⁿ`, `n ≥ 1`, is zero.
-/
theorem sch_hasse_pow {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp4 : p % 4 = 3) {n : ℕ} (hn : 1 ≤ n) :
    (schCurve K).hasseInvariant (p ^ n) = 0 := by
  have hp : p.Prime := Fact.out
  have hsch : schCurve K = RH.FreyStitch.freyAB (1 : K) 1 := by
    ext <;> simp [schCurve, RH.FreyStitch.freyAB]
  obtain ⟨m, hm⟩ : Odd (p ^ n) := (hp.odd_of_ne_two (by omega)).pow
  rw [hsch, hm, RH.BilliardBound.hasse_schwarzschild]
  split_ifs with h2
  · obtain ⟨k, hk⟩ := h2
    have hmod := half_mod_prime (r := p / 2) (by omega) hn hm.symm
    have hlt := sch_digit hp4 (by omega) hk hmod
    have hdvd := prime_dvd_choose_of_mod_lt (p := p) (show m % p < (m / 2) % p by
      rw [hmod, show m / 2 = k by omega]; exact hlt)
    rw [(CharP.cast_eq_zero_iff K p _).2 hdvd, mul_zero, mul_zero]
  · rw [mul_zero]

/-- **`y² = x³ + 1` at `pⁿ`**: over a field of characteristic `p ≡ 2 mod 3`, `p ≠ 2`, its Hasse invariant at `pⁿ`, `n ≥ 1`,
is zero. -/
theorem flux_hasse_pow {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp3 : p % 3 = 2) (hp2 : p ≠ 2)
    {n : ℕ} (hn : 1 ≤ n) : (fluxE K).hasseInvariant (p ^ n) = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  obtain ⟨m, hm⟩ : Odd (p ^ n) := (hp.odd_of_ne_two hp2).pow
  rw [show fluxE K = RH.BilliardBound.fluxCurve K from rfl, hm, RH.BilliardBound.hasse_flux]
  split_ifs with h3
  · obtain ⟨j, hj⟩ := h3
    have hmod := half_mod_prime (r := p / 2) (by omega) hn hm.symm
    have hlt := flux_digit hp3 (by omega) hj.symm hmod
    have hdvd := prime_dvd_choose_of_mod_lt (p := p) (show m % p < (2 * m / 3) % p by
      rw [hmod, show 2 * m / 3 = j by omega]; exact hlt)
    rw [(CharP.cast_eq_zero_iff K p _).2 hdvd, mul_zero]
  · rw [mul_zero]

/-! ## 3. No `p`-torsion over a finite field -/

/-- **`y² = x³ − x` over a finite field**: in characteristic `p ≡ 3 mod 4` it has no nonzero point of order `p`. -/
theorem sch_noTorsion_of_finite {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp4 : p % 4 = 3) : ∀ P : (schCurve K).toAffine.Point, p • P = 0 → P = 0 := by
  have : (schCurve K).IsElliptic := schCurve_isElliptic (p := p) (by omega)
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  exact RH.FreyStitch.noTorsion_of_hasse_eq_zero (by omega) _
    (by rw [hn]; exact sch_hasse_pow hp4 (Nat.succ_le_of_lt n.pos))

/-- **`y² = x³ + 1` over a finite field**: in characteristic `p ≡ 2 mod 3`, `p ≠ 2`, it has no nonzero point of order `p`. -/
theorem flux_noTorsion_of_finite {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp3 : p % 3 = 2) (hp2 : p ≠ 2) : ∀ P : (fluxE K).toAffine.Point, p • P = 0 → P = 0 := by
  have : (fluxE K).IsElliptic := fluxE_isElliptic (p := p) hp2 (by omega)
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  exact RH.FreyStitch.noTorsion_of_hasse_eq_zero hp2 _
    (by rw [hn]; exact flux_hasse_pow hp3 hp2 (Nat.succ_le_of_lt n.pos))

/-! ## 4. Descent to a finite subfield -/

/-- **A point of order `p` lives over a finite field.** For a curve `W₀` over `𝔽_p` and `κ` algebraic over `𝔽_p`: if over
every finite field `K` over `𝔽_p` no nonzero point of `W₀ ⊗ K` has order `p`, then none over `κ` does. A point `(x, y)` of
order `p` over `κ` is the image of the point `(x, y)` over the finite field `𝔽_p(x, y)`, and the map is an injective group
map. -/
theorem noTorsion_of_finiteSubfields {p : ℕ} [Fact p.Prime] (W₀ : WeierstrassCurve (ZMod p))
    {κ : Type} [Field κ] [DecidableEq κ] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ]
    (hfin : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K],
      ∀ P : (W₀.map (algebraMap (ZMod p) K)).toAffine.Point, p • P = 0 → P = 0) :
    ∀ P : (W₀.map (algebraMap (ZMod p) κ)).toAffine.Point, p • P = 0 → P = 0 := by
  rintro (_ | ⟨x, y, h⟩) hP
  · rfl
  exfalso
  let K : IntermediateField (ZMod p) κ := IntermediateField.adjoin (ZMod p) ({x, y} : Set κ)
  have : FiniteDimensional (ZMod p) K :=
    IntermediateField.finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have : Finite K := Module.finite_of_finite (ZMod p)
  let : Fintype K := Fintype.ofFinite K
  have hxK : x ∈ K := IntermediateField.subset_adjoin (ZMod p) ({x, y} : Set κ) (Set.mem_insert x _)
  have hyK : y ∈ K :=
    IntermediateField.subset_adjoin (ZMod p) ({x, y} : Set κ) (Set.mem_insert_of_mem x (Set.mem_singleton y))
  let f : K →+* κ := algebraMap K κ
  have hW : (W₀.map (algebraMap (ZMod p) K)).map f = W₀.map (algebraMap (ZMod p) κ) := by
    rw [WeierstrassCurve.map_map]
    congr 1
  have h₁ : ((W₀.map (algebraMap (ZMod p) K)).map f).toAffine.Nonsingular (f ⟨x, hxK⟩) (f ⟨y, hyK⟩) := by
    rw [hW]
    exact h
  have h' := ((W₀.map (algebraMap (ZMod p) K)).toAffine.map_nonsingular f.injective _ _).mp h₁
  have hQ : pointAddEquivOfEq hW (ratPointHom f (.some _ _ h')) = .some x y h := by
    rw [ratPointHom_apply, ratPointMap_some, pointAddEquivOfEq_some]
    rfl
  have hinj : Function.Injective (fun P => pointAddEquivOfEq hW (ratPointHom f P)) :=
    (pointAddEquivOfEq hW).injective.comp (ratPointMap_injective f)
  have hP₀ : p • (Affine.Point.some _ _ h' : (W₀.map (algebraMap (ZMod p) K)).toAffine.Point) = 0 := by
    apply hinj
    show pointAddEquivOfEq hW (ratPointHom f (p • _)) = pointAddEquivOfEq hW (ratPointHom f 0)
    rw [map_nsmul, map_nsmul, hQ, hP, map_zero, map_zero]
  exact Affine.Point.some_ne_zero h' (hfin K _ hP₀)

/-! ## 5. The two curves over the closure -/

/-- **The Schwarzschild epoch is supersingular over `κ`**: for `p ≡ 3 mod 4` and `κ` algebraic over `𝔽_p`, no nonzero point
of `y² = x³ − x` over `κ` has order `p`. -/
theorem schCurve_supersingular {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {κ : Type} [Field κ] [DecidableEq κ]
    [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] :
    ∀ P : (schCurve κ).toAffine.Point, p • P = 0 → P = 0 := by
  have hmap : ∀ (L : Type) [Field L] [Algebra (ZMod p) L],
      (schCurve (ZMod p)).map (algebraMap (ZMod p) L) = schCurve L := by
    intro L _ _
    ext <;> simp [schCurve]
  rw [← hmap κ]
  refine noTorsion_of_finiteSubfields (schCurve (ZMod p)) fun K _ _ _ _ => ?_
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  rw [hmap K]
  exact sch_noTorsion_of_finite hp4

/-- **The flux corner is supersingular over `κ`**: for `p ≡ 2 mod 3`, `p ≠ 2`, and `κ` algebraic over `𝔽_p`, no nonzero
point of `y² = x³ + 1` over `κ` has order `p`. -/
theorem fluxE_supersingular {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2) {κ : Type} [Field κ] [DecidableEq κ]
    [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] :
    ∀ P : (fluxE κ).toAffine.Point, p • P = 0 → P = 0 := by
  have hmap : ∀ (L : Type) [Field L] [Algebra (ZMod p) L],
      (fluxE (ZMod p)).map (algebraMap (ZMod p) L) = fluxE L := by
    intro L _ _
    ext <;> simp [fluxE]
  rw [← hmap κ]
  refine noTorsion_of_finiteSubfields (fluxE (ZMod p)) fun K _ _ _ _ => ?_
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  rw [hmap K]
  exact flux_noTorsion_of_finite hp3 hp2

/-! ## 6. The quaternion structures without the hypothesis -/

/-- **The Schwarzschild epoch at an inert prime is the quaternion algebra `(−1, −p)`**: at `p ≡ 3 mod 4`, `p ≥ 5`, over
`κ` algebraically closed and algebraic over `𝔽_p`, the endomorphism ring of `y² = x³ − x` contains `ι`, `π` with
`ι² = −1`, `π² = −p`, `πι = −ιπ`. On the proof path: `schwarzschild_quaternion_of_flt` with its hypothesis discharged by
`schCurve_supersingular`. -/
theorem schwarzschild_quaternion_algClosed (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp5 : 5 ≤ p)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] :
    ∃ ι π : ↥(WeierstrassCurve.rationalEndSubring κ (schCurve κ)),
      ι * ι = -1 ∧ π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (schCurve κ))) ∧ π * ι = -(ι * π) :=
  schwarzschild_quaternion_of_flt hD hCD hfin p hp4 hp5 κ (schCurve_supersingular hp4)

/-- **The flux corner at `p ≡ 2 mod 3` is the quaternion algebra `(−3, −p)`**: at `p ≡ 2 mod 3`, `p ≥ 5`, over `κ`
algebraically closed and algebraic over `𝔽_p`, the endomorphism ring of `y² = x³ + 1` contains `ρ`, `π` with `ρ³ = 1`,
`ρ² + ρ + 1 = 0`, `π² = −p`, `πρ = ρ²π`, `(2ρ + 1)² = −3`, `π(2ρ + 1) = −(2ρ + 1)π`. On the proof path:
`flux_quaternion_of_flt` with its hypothesis discharged by `fluxE_supersingular`. -/
theorem flux_quaternion_algClosed (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 2) (hp5 : 5 ≤ p)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] :
    ∃ ρ π : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ)),
      ρ * ρ * ρ = 1 ∧ ρ * ρ + ρ + 1 = 0 ∧ π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ))) ∧
        π * ρ = ρ * ρ * π ∧ (2 * ρ + 1) * (2 * ρ + 1) = -3 ∧ π * (2 * ρ + 1) = -((2 * ρ + 1) * π) :=
  flux_quaternion_of_flt hD hCD hfin p hp3 hp5 κ (fluxE_supersingular hp3 (by omega))

end RH.OggShtuka
