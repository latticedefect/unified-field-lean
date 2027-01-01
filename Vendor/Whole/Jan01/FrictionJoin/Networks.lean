import Vendor.Whole.Jan01.FrictionJoin.Streams
import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The viscosity of a supersingular network is a count of points, and Ramanujan's bound is a bound on it

**In plain words.** Take the network of a prime level, with `q + 1` doors out of every room, and let the quanta of `Streams.lean` hop on it. For a speed that is an eigenfunction with the eigenvalue `λ` the viscosity is
`(c²/r)⟨v²⟩ · (q + 1)/(q + 1 − λ)`. When `λ` is the trace of an elliptic curve, `q + 1 − λ` is its number of points over the field of `q` elements. So **the more points the curve has, the thinner the fluid**. Ramanujan's bound
says that the viscosity of every speed stays between `(q + 1)/(√q + 1)²` and `(q + 1)/(√q − 1)²` times `(c²/r)⟨v²⟩`, and for a large prime every network of every level is the same fluid, `(c²/r)⟨v²⟩`.

* **`family_bounds`**: the two ends, for any family with Ramanujan's bound, for every speed of mean zero.
* **`family_eigen`**, **`family_points`**: the viscosity of an eigenfunction, and the count of points.
* **`family_large`**: for `q ≥ 16` the viscosity differs from `(c²/r)⟨v²⟩` by at most the part `4/√q` of it.
* **`viscosity_every_level`**: for every prime level `p` and every prime `ℓ ≠ p`, on the supersingular Hecke matrix: every speed of mean zero has one echo, its viscosity is between the two ends, and the gas with that speed goes to the shear
  wave with that viscosity. Ramanujan's bound is a theorem there (`RH.FltInputs.ramanujan_every_level`).
* **`level11`**: at level 11 the speed `(2, −3)` has the viscosity `(3/5)` at the prime 2 and `(4/5)` at the prime 3, times `(c²/r)⟨v²⟩`, and 5 is the number of points of `X₀(11)` over both fields.
* **`two_streams`**: two rooms with one door, the gas of two streams: `c²/(2r)`, the least there is (`viscosity_least`).

**Triviality check.** `family_points` is `family_eigen` with the definition of the trace put in. What has content is under it: that the number in `family_eigen` is the decay rate of the slow mode is `kinetic_limit`, and that it cannot leave
the band is Ramanujan's theorem. The gap `(√q − 1)²/(q + 1)` is `HalfStepFamily.one_sub_r`, already the rate at which the walk loses its entropy (`dissipation_ge`); here the same number is the largest friction.

**What it does not say.** `family_points` asks that the eigenvalue be the trace of the curve; it does not find the curve. At level 11 the numbers agree by computation in both cases. Which curve goes with which speed at every prime is modularity
and is not used. The lines along which the quanta run, their speed `c` and the rate `r` are put in by hand: the network gives the hops only.

Used by name: `HalfStepFamily`, `Ramanujan`, `walk`, `r`, `one_sub_r`, `r_sq`, `contracts`, `level11_two`, `level11_three` (`Vendor/Nov17/LatticeClasses.lean`), `ramanujan_every_level` (`Dec23/FltInputs`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.Friction

open Finset YangMills Filter Topology ModularCurve

/-! ## 1. Families with Ramanujan's bound -/

section family

variable {ι : Type*} [Fintype ι] {F : HalfStepFamily ι} {v ψ : ι → ℝ} {r c : ℝ}

theorem r_lt_one (hq : 2 ≤ F.q) : F.r < 1 := by
  have h1 : (2 : ℝ) ≤ F.q := by exact_mod_cast hq
  have h2 : 1 < √(F.q : ℝ) := Real.lt_sqrt_of_sq_lt (by linarith)
  have h3 : 0 < 1 - F.r := by
    rw [F.one_sub_r_vendored]
    have : 0 < √(F.q : ℝ) - 1 := by linarith
    positivity
  linarith

theorem contracts_r (h : F.Ramanujan) : F.walk.Contracts (F.r ^ 2) := by rw [F.r_sq_vendored]; exact F.contracts_vendored h

/-- **With Ramanujan's bound the network is in one piece.** -/
theorem family_mixes (h : F.Ramanujan) (hq : 2 ≤ F.q) : Mixes F.walk :=
  mixes_of_contracts F.walk (by have := F.r_nonneg_vendored; have := r_lt_one hq; nlinarith) (contracts_r h)

theorem one_add_r : 1 + F.r = (√(F.q : ℝ) + 1) ^ 2 / ((F.q : ℝ) + 1) := by
  have h1 := F.one_sub_r_vendored
  have h2 : (F.q : ℝ) + 1 ≠ 0 := by positivity
  have h3 := Real.sq_sqrt (Nat.cast_nonneg F.q : (0 : ℝ) ≤ F.q)
  have h4 : F.r = 1 - (√(F.q : ℝ) - 1) ^ 2 / ((F.q : ℝ) + 1) := by linarith
  rw [h4]; field_simp; linear_combination (-2 : ℝ) * h3

/-- **Ramanujan's bound is a bound on the viscosity.** -/
theorem family_bounds [Nonempty ι] (h : F.Ramanujan) (hq : 2 ≤ F.q) (hψ : Echo F.walk v ψ) (hr : 0 < r) :
    c ^ 2 / r * meanSq F.walk v * (((F.q : ℝ) + 1) / (√(F.q : ℝ) + 1) ^ 2) ≤ viscosity F.walk r c v ψ ∧
      viscosity F.walk r c v ψ ≤ c ^ 2 / r * meanSq F.walk v * (((F.q : ℝ) + 1) / (√(F.q : ℝ) - 1) ^ 2) := by
  have h1 := viscosity_bounds (c := c) hψ hr F.r_nonneg_vendored (r_lt_one hq) (contracts_r h)
  rw [F.one_sub_r_vendored, one_add_r, div_div_eq_mul_div, div_div_eq_mul_div] at h1
  simpa only [mul_assoc, mul_div_assoc] using h1

theorem walk_step (u : ι → ℝ) (i : ι) : F.walk.step u i = (∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) := by
  show ∑ j, (F.count i j : ℝ) / ((F.q : ℝ) + 1) * u j = _
  rw [sum_div]; exact sum_congr rfl fun j _ => by ring

/-- **The viscosity of an eigenfunction**: `(q + 1)/(q + 1 − λ)`. -/
theorem family_eigen (hv : ∑ i, F.mass i * v i = 0) {lam : ℝ} (hlam : lam ≠ F.q + 1) (he : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) :
    ∃ ψ, Echo F.walk v ψ ∧ ∀ r c : ℝ, viscosity F.walk r c v ψ = c ^ 2 / r * meanSq F.walk v * (((F.q : ℝ) + 1) / (F.q + 1 - lam)) := by
  have hq : (F.q : ℝ) + 1 ≠ 0 := by positivity
  have h1 : (F.q : ℝ) + 1 - lam ≠ 0 := sub_ne_zero.2 hlam.symm
  refine ⟨_, echo_eigen (w := F.walk) (v := v) (μ := lam / (F.q + 1)) hv (fun h => hlam ((div_eq_one_iff_eq hq).1 h)) fun i => by rw [walk_step, he]; ring, fun r c => ?_⟩
  rw [viscosity_eigen, one_sub_div hq, div_div_eq_mul_div]; ring

/-- **The more points, the thinner the fluid**: if the eigenvalue is the trace of the curve `W` over the field of `q` elements, the viscosity is `(q + 1)/#W` times `(c²/r)⟨v²⟩`. -/
theorem family_points [Nonempty ι] (h : F.Ramanujan) (hq : 2 ≤ F.q) (hv0 : v ≠ 0) (hv : ∑ i, F.mass i * v i = 0) (W : WeierstrassCurve (ZMod F.q))
    (he : ∀ i, ∑ j, (F.count i j : ℝ) * v j = ((F.q : ℝ) + 1 - Nat.card W.toAffine.Point) * v i) :
    0 < Nat.card W.toAffine.Point ∧ ∃ ψ, Echo F.walk v ψ ∧ ∀ r c : ℝ, viscosity F.walk r c v ψ = c ^ 2 / r * meanSq F.walk v * (((F.q : ℝ) + 1) / Nat.card W.toAffine.Point) := by
  have hn : (Nat.card W.toAffine.Point : ℝ) ≠ 0 := fun h0 => hv0 (by
    refine family_mixes h hq v hv ?_
    have e : F.walk.step v = v := funext fun i => by
      have hq' : (F.q : ℝ) + 1 ≠ 0 := by positivity
      rw [walk_step, he, h0, sub_zero, mul_div_cancel_left₀ _ hq']
    rw [loss_ip, e, sub_self])
  obtain ⟨ψ, h1, h2⟩ := family_eigen hv (lam := (F.q : ℝ) + 1 - Nat.card W.toAffine.Point) (fun h => hn (by linarith)) he
  exact ⟨Nat.pos_of_ne_zero (by exact_mod_cast hn), ψ, h1, fun r c => by rw [h2, sub_sub_cancel]⟩

/-- **For a large prime every network is the same fluid.** -/
theorem family_large [Nonempty ι] (h : F.Ramanujan) (hq : 16 ≤ F.q) (hψ : Echo F.walk v ψ) (hr : 0 < r) :
    |viscosity F.walk r c v ψ - c ^ 2 / r * meanSq F.walk v| ≤ 4 / √(F.q : ℝ) * (c ^ 2 / r * meanSq F.walk v) := by
  have hq' : (16 : ℝ) ≤ F.q := by exact_mod_cast hq
  have hs : 4 ≤ √(F.q : ℝ) := Real.le_sqrt_of_sq_le (by rw [show (4 : ℝ) ^ 2 = 16 by norm_num]; exact hq')
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ F.q by linarith)
  have h1 := viscosity_bounds (c := c) hψ hr F.r_nonneg_vendored (r_lt_one (by omega)) (contracts_r h)
  have r0 := F.r_nonneg_vendored
  have r1 : F.r ≤ 2 / √(F.q : ℝ) := by
    unfold HalfStepFamily.r
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have r2 : 2 / √(F.q : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have hX : 0 ≤ c ^ 2 / r * meanSq F.walk v := by
    have := F.walk.total_pos_vendored; have := F.walk.ip_self_nonneg_vendored v; unfold meanSq; positivity
  have e4 : 4 / √(F.q : ℝ) = 2 * (2 / √(F.q : ℝ)) := by ring
  have up : 1 / (1 - F.r) ≤ 1 + 2 * F.r := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have lo : 1 - F.r ≤ 1 / (1 + F.r) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have u1 := mul_le_mul_of_nonneg_left up hX
  have l1 := mul_le_mul_of_nonneg_left lo hX
  have a1 : c ^ 2 / r * (meanSq F.walk v / (1 - F.r)) = c ^ 2 / r * meanSq F.walk v * (1 / (1 - F.r)) := by ring
  have a2 : c ^ 2 / r * (meanSq F.walk v / (1 + F.r)) = c ^ 2 / r * meanSq F.walk v * (1 / (1 + F.r)) := by ring
  rw [a1, a2] at h1
  have m1 := mul_le_mul_of_nonneg_right r1 hX
  have m0 := mul_nonneg r0 hX
  rw [e4, abs_le]
  constructor <;> nlinarith [h1.1, h1.2]

end family

/-! ## 2. Every prime level -/

/-- **The fluid of the supersingular network, at every prime level and every prime.** -/
theorem viscosity_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧ (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      ∀ v, F.walk.wsum v = 0 → ∃ ψ, Echo F.walk v ψ ∧ (∀ χ, Echo F.walk v χ → χ = ψ) ∧ ∀ r c : ℝ, 0 < r →
        (c ^ 2 / r * meanSq F.walk v * ((((ℓ : ℕ) : ℝ) + 1) / (√((ℓ : ℕ) : ℝ) + 1) ^ 2) ≤ viscosity F.walk r c v ψ ∧
          viscosity F.walk r c v ψ ≤ c ^ 2 / r * meanSq F.walk v * ((((ℓ : ℕ) : ℝ) + 1) / (√((ℓ : ℕ) : ℝ) - 1) ^ 2)) ∧
        ∀ k : ℝ, ∃ f : ℝ → _ → ℝ → ℝ → ℝ, (∀ ε, ε ≠ 0 → Gas F.walk r c ε v (f ε)) ∧ (∀ ε i y, f ε i 0 y = Real.cos (k * y)) ∧
          ∀ i t y, 0 ≤ t → Tendsto (fun ε => f ε i t y) (𝓝[≠] 0) (𝓝 (shear (viscosity F.walk r c v ψ) k t y)) := by
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have h2 : 2 ≤ F.q := by rw [hq]; exact ℓ.2.two_le
  have hmix := family_mixes hR h2
  refine ⟨F, hq, hc, hm, fun v hv => ?_⟩
  obtain ⟨ψ, hψ, hu⟩ := exists_echo F.walk hmix hv
  refine ⟨ψ, hψ, hu, fun r c hr => ⟨?_, fun k => ?_⟩⟩
  · have := family_bounds (c := c) hR h2 hψ hr
    rwa [hq] at this
  · obtain ⟨f, h1, h3, -, h4⟩ := kinetic_limit hmix (c := c) hr k hψ
    exact ⟨f, h1, h3, h4⟩

/-! ## 3. Level 11, and the two streams -/

/-- The speed that is an eigenfunction at level 11. -/
def v11 : Fin 2 → ℝ := ![2, -3]

/-- **Level 11**: the viscosities at the primes 2 and 3 are `3/5` and `4/5`, and 5 is the number of points of `X₀(11)`, `y² + y = x³ − x² − 10x − 20`, over the fields of two and of three elements (the affine ones and the one at infinity). -/
theorem level11 :
    (∃ ψ, Echo level11_two.walk v11 ψ ∧ ∀ r c : ℝ, viscosity level11_two.walk r c v11 ψ = c ^ 2 / r * meanSq level11_two.walk v11 * (3 / 5)) ∧
      (∃ ψ, Echo level11_three.walk v11 ψ ∧ ∀ r c : ℝ, viscosity level11_three.walk r c v11 ψ = c ^ 2 / r * meanSq level11_three.walk v11 * (4 / 5)) ∧
      Fintype.card {z : ZMod 2 × ZMod 2 // z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2 - 10 * z.1 - 20} + 1 = 5 ∧
      Fintype.card {z : ZMod 3 × ZMod 3 // z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2 - 10 * z.1 - 20} + 1 = 5 := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · obtain ⟨ψ, h1, h2⟩ := family_eigen (F := level11_two) (v := v11) (lam := -2) (by simp [level11_two, v11, Fin.sum_univ_two]; norm_num) (by simp [level11_two]; norm_num)
      (by intro i; fin_cases i <;> simp [level11_two, v11, Fin.sum_univ_two] <;> norm_num)
    refine ⟨ψ, h1, fun r c => ?_⟩
    rw [h2]; congr 1; simp [level11_two]; norm_num
  · obtain ⟨ψ, h1, h2⟩ := family_eigen (F := level11_three) (v := v11) (lam := -1) (by simp [level11_three, v11, Fin.sum_univ_two]; norm_num) (by simp [level11_three]; norm_num)
      (by intro i; fin_cases i <;> simp [level11_three, v11, Fin.sum_univ_two] <;> norm_num)
    refine ⟨ψ, h1, fun r c => ?_⟩
    rw [h2]; congr 1; simp [level11_three]; norm_num

/-- Two rooms and one door. -/
def swap : Walk (Fin 2) where
  π := fun _ => 1
  P := ![![0, 1], ![1, 0]]
  π_pos := fun _ => one_pos
  P_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> simp
  ward := fun i => by fin_cases i <;> simp [Fin.sum_univ_two]
  balance := fun i j => by fin_cases i <;> fin_cases j <;> simp

theorem swap_mixes : Mixes swap := fun u hu h => by
  have h0 : u 0 + u 1 = 0 := by simpa [swap, Walk.wsum, Fin.sum_univ_two] using hu
  have h1 : (u 0 - u 1) ^ 2 = 0 := by
    simp [Walk.loss, Walk.c, swap, Fin.sum_univ_two] at h
    nlinarith
  have h2 := pow_eq_zero_iff two_ne_zero |>.1 h1
  funext i; fin_cases i
  · show u 0 = 0; linarith
  · show u 1 = 0; linarith

/-- **The gas of two streams**: speeds `c` and `−c`, a swap at the rate `r`, and the viscosity `c²/(2r)`. -/
theorem two_streams {r : ℝ} (hr : 0 < r) (c k : ℝ) :
    ∃ f : ℝ → Fin 2 → ℝ → ℝ → ℝ, (∀ ε, ε ≠ 0 → Gas swap r c ε ![1, -1] (f ε)) ∧ (∀ ε i y, f ε i 0 y = Real.cos (k * y)) ∧
      ∀ i t y, 0 ≤ t → Tendsto (fun ε => f ε i t y) (𝓝[≠] 0) (𝓝 (shear (c ^ 2 / (2 * r)) k t y)) := by
  have he : Echo swap ![1, -1] fun i => ![1, -1] i / (1 - (-1)) :=
    echo_eigen (by simp [swap, Walk.wsum, Fin.sum_univ_two]) (by norm_num) fun i => by fin_cases i <;> simp [swap, Walk.step, Fin.sum_univ_two]
  obtain ⟨f, h1, h2, -, h3⟩ := kinetic_limit swap_mixes (c := c) hr k he
  refine ⟨f, h1, h2, ?_⟩
  have e : viscosity swap r c ![1, -1] (fun i => ![1, -1] i / (1 - (-1))) = c ^ 2 / (2 * r) := by
    rw [viscosity_eigen]
    have : meanSq swap ![1, -1] = 1 := by simp [meanSq, Walk.ip, Walk.total, swap, Fin.sum_univ_two]
    rw [this]; field_simp; norm_num
  rwa [e] at h3

end RH.Friction

#print axioms RH.Friction.family_bounds
#print axioms RH.Friction.family_points
#print axioms RH.Friction.family_large
#print axioms RH.Friction.viscosity_every_level
#print axioms RH.Friction.level11
#print axioms RH.Friction.two_streams
