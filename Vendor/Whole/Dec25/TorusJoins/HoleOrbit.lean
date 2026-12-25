import Vendor.Whole.Dec24.GravityLaw.HoleBilliard
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.TraceAdm
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.OrbitClasses

/-!
# The closed path of a prime's hole is a closed orbit of the table, with its own term in the trace formula

A join between Root II's rotating hole and Root I's trace formula (`dag/plans/2026-12-25_big_picture.md` §5, C4).

**Used by name.**
* The hole: `RH.GravityLaw.HoleBilliard.pellSol`, `pellSol_prop`, `pellSol_fund`, `pellUnit`, `one_lt_pellUnit`, `period`,
  `period_pos`, `period_eq_arcosh`, `cycle`, `cycle_det`, `cycle_ne_one`, `chi_cycle`, `rung_closes_up`,
  `period_div_log_irrational` (`Vendor/Whole/Dec24/GravityLaw/HoleBilliard.lean`); `RH.GravityLaw.HoleTable.gl`, `gl_val`
  (`HoleTable.lean`).
* The table's classes and the trace formula: `RH.GravityLaw.ClassicalLimit.wr`, `wr_surj`, `stab_rel`, `conj_td`, `mkInv`,
  `cls_smul_val` (`ClassicalLimit/Classes.lean`, `Unfold.lean`); `pHyp`, `repH`, `cov_hyp`, `CG`, `xO_mem`, `orbT_mem`, `fix_CG`,
  `un_val`, `one_lt_lamT`, `lenT_eq`, `sgnT_eq`, `epsT` (`ClassicalLimit/HypClasses.lean`); `trace_fix`, `inv_irr`
  (`ClassicalLimit/OrbitClasses.lean`); `ellO`, `orbW`, `wtT` (`OrbitSum.lean`, `OrbTerms.lean`); `orbTerm`, `orbTerm_eq`,
  `oddTraceData`, `odd_trace_formula`, `Adm`, `gF` (`ClassicalLimit/TraceAdm.lean`).

**New here.**
* `cycleCls hp`: the cycle of the hole of `p` is a hyperbolic class of the table's group `W` (trace `2x`, determinant `1`).
* **`hole_orbit`**: there is a closed orbit `O` of the Gauss map and a number of turns `r + 1` whose class in `W` is that of the
  hole's cycle, with `ellO (O, r) = (r + 1) · lenT O = ℓ(p)` and sign `+1`. The length is derived, not assumed: from the conjugacy,
  `λ^{r+1} + λ^{−(r+1)} = 2x` for the multiplier `λ` of the orbit, so `(r + 1) · 2 log λ = 2 arcosh x = ℓ(p)`.
* **`hole_trace_term`**: the term of the trace formula of the odd waves (`odd_trace_formula`) at that orbit is
  `lenT O / (2 sinh(ℓ(p)/2)) · g(ℓ(p))`, `g` the cosine transform of the test function.
* **`period_injective`**: distinct primes have distinct periods (`ℓ(p) = ℓ(p')` forces `p(p+1)²y² = p'(p'+1)²y'²`, impossible for
  distinct primes by the parity of the `p`-adic valuation). So **`prime_holes`**: the holes of the primes are distinct terms of the
  orbit sum, and their sum `Σ_p lenT O_p g(ℓ(p))/(2 sinh(ℓ(p)/2))` converges absolutely for every admissible test function.
* **`not_primitive_three`**: **the cycle of the hole of `3` is not primitive.** The fundamental solution of `x² − 192y² = 1` is
  `(97, 7)` (`pell_three`), and the cycle `z ↦ (97z − 28)/(−336z + 97)` is the square of `δ = (7, −2; −24, 7)` in `W`; so
  `ℓ(3) = 4 arcosh 7` is twice the length of the closed geodesic of `δ`. This file proves the matrix identity and the length
  identity; that the hole's path itself comes back under `δ` after half the period follows from `hole_cycle` and is not stated
  here (an independent check proved it in a check file, 2026-12-25). This answers the question left open in `HoleBilliard.lean` ("whether `cycle hp` is a primitive element of `W`") in the
  negative at `p = 3`.
* `hole_axis`: the cycle's axis is the half circle `|z| = Ω₊` whose ends `±Ω₊` are the roots of `p(p+1)² X² − 4`, a form of
  discriminant `16p(p+1)²` with squarefree part `p`: the hole of `p` lies on a closed geodesic of `ℚ(√p)`.
* `hole_clock`: `n ℓ(p) ≠ m log p` for all naturals `m`, `n > 0` (`two_clocks`): the hole's orbit length is never a rational multiple
  of the prime's own clock.

**Not done.** The Selberg product `selbergZeta` of `ClassicalLimit/SelbergProduct.lean` is over the primitive classes of `SL₂(ℤ)`
(`Orb`); the class of the hole is identified here among the orbits `OrbT × ℕ` of the trace formula, not among `Orb`, so the hole's
factor `Π_k (1 − e^{−(s+k)ℓ₀})` of the Selberg product (with `ℓ₀` the primitive length) is not written.

**Triviality check.** `hole_orbit` is not true by construction: its length equality is derived from the classification `cov_hyp`
and the trace of the orbit's matrix. `period_injective` is a genuine arithmetic fact. `not_primitive_three` is a computation that
refutes primitivity at `p = 3`; it says nothing about other primes (at `p = 2` the cycle `(17, −8; −36, 17)` has no square root,
since `(γ + 1)/6` is not integral, but cube and higher roots are not excluded here).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TorusJoins

open Real Filter Set RH.BilliardBound RH.GravityLaw RH.GravityLaw.HoleBilliard RH.GravityLaw.HoleTable
  RH.GravityLaw.ClassicalLimit RH.GravityLaw.WaveBasis

variable {p : ℕ}

/-! ## 1. The cycle is a hyperbolic class -/

/-- The integer matrix of the cycle of the hole of `p`, `(x, −4y; −p(p + 1)²y, x)`. -/
def cycleMat (hp : p.Prime) : G2 := gl _ _ _ _ (cycle_det hp)

theorem cycle_eq_wr (hp : p.Prime) : cycle hp = wr (cycleMat hp) := Subtype.ext rfl

theorem cycleMat_det (hp : p.Prime) : (cycleMat hp).val.det = 1 := by
  rw [cycleMat, gl_val, Matrix.det_fin_two_of]; exact cycle_det hp

theorem cycleMat_trace (hp : p.Prime) : (cycleMat hp).val.trace = 2 * (pellSol hp).x := by
  rw [cycleMat, gl_val, Matrix.trace_fin_two_of]; ring

theorem cycle_mem (hp : p.Prime) : cycle hp ∈ (mkInv pHyp).car := by
  refine ⟨cycleMat hp, (cycle_eq_wr hp).symm, Or.inl ⟨cycleMat_det hp, ?_⟩, cycle_ne_one hp⟩
  rw [cycleMat_trace]
  have := (pellSol_prop hp).1
  nlinarith

/-- **The cycle of the hole of `p` as a hyperbolic class of the table's group.** -/
def cycleCls (hp : p.Prime) : Cls (mkInv pHyp) := ⟨cycle hp, cycle_mem hp⟩

/-- Conjugate elements of `W` have the same determinant and the same trace up to sign. -/
theorem conj_trace_det {A B C : G2} (h : wr A * wr B * (wr A)⁻¹ = wr C) :
    (B.val.trace = C.val.trace ∨ B.val.trace = -C.val.trace) ∧ B.val.det = C.val.det := by
  obtain ⟨h2, h3⟩ := conj_td A B
  rcases stab_rel h with h1 | h1
  · have e : (A * B * A⁻¹).val = C.val := by
      rw [Units.val_mul, Units.val_mul, h1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [e] at h2 h3
    exact ⟨Or.inl h2.symm, h3.symm⟩
  · have e : (A * B * A⁻¹).val = -C.val := by
      rw [Units.val_mul, Units.val_mul, h1, neg_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [e, Matrix.trace_neg] at h2
    rw [e, Matrix.det_neg] at h3
    refine ⟨Or.inr h2.symm, ?_⟩
    rw [← h3]
    simp

/-! ## 2. The closed orbit of the hole and its length -/

/-- **The hole of `p` is a closed orbit of the table**: there are a closed orbit `O` of the Gauss map and a number of turns `r + 1`
with the class of `O` run `r + 1` times equal to the class of the hole's cycle, the length `ellO (O, r) = (r + 1) lenT O` equal to the
period `ℓ(p) = 2 arcosh x` of the hole's path, and the sign `(−1)^{(r+1)n}` of the trace formula equal to `1`. -/
theorem hole_orbit (hp : p.Prime) : ∃ q : OrbT × ℕ, (∃ g : BilliardBound.W, g • repH q = cycleCls hp) ∧ ellO q = period hp ∧
    sgnT q.1 (q.2 + 1) = 1 := by
  obtain ⟨q, g, hg⟩ := cov_hyp (cycleCls hp)
  refine ⟨q, ⟨g, hg⟩, ?_⟩
  obtain ⟨A, rfl⟩ := wr_surj g
  have h1 : wr A * wr (CG (xO q.1) ^ (q.2 + 1)) * (wr A)⁻¹ = wr (cycleMat hp) := by
    have := congrArg Cls.val hg
    rw [cls_smul_val] at this
    rw [← cycle_eq_wr]; exact this
  obtain ⟨htr, hdet⟩ := conj_trace_det h1
  have hx := xO_mem q.1
  have hirr : Irrational (xO q.1)⁻¹ := inv_irr (orbT_mem hx)
  obtain ⟨hmob, hdn⟩ := fix_CG hx (q.2 + 1)
  have htf := trace_fix (un_val (CG (xO q.1) ^ (q.2 + 1))) hirr hmob
  rw [hdn] at htf
  have hd1 : (((CG (xO q.1) ^ (q.2 + 1)).val.det : ℤ) : ℝ) = 1 := by rw [hdet, cycleMat_det]; norm_num
  rw [hd1] at htf
  have hX1 : (1 : ℝ) < (pellSol hp).x := by exact_mod_cast (pellSol_prop hp).1
  have hL1 : 1 < lamT (xO q.1) ^ (q.2 + 1) := one_lt_pow₀ (one_lt_lamT hx) (by omega)
  set L := lamT (xO q.1) ^ (q.2 + 1) with hLdef
  have hL0 : 0 < L := by linarith
  have hsum : L + L⁻¹ = 2 * (pellSol hp).x := by
    rcases htr with h | h
    · rw [h, cycleMat_trace] at htf
      push_cast at htf
      field_simp
      nlinarith
    · rw [h, cycleMat_trace] at htf
      push_cast at htf
      nlinarith
  refine ⟨?_, ?_⟩
  · have hlog : ellO q = 2 * Real.log L := by
      rw [ellO, lenT_eq, hLdef, Real.log_pow]; push_cast; ring
    rw [hlog, period_eq_arcosh]
    congr 1
    have hc : Real.cosh (Real.log L) = (pellSol hp).x := by
      rw [Real.cosh_log hL0]; linarith
    rw [← hc, Real.arcosh_cosh (Real.log_nonneg hL1.le)]
  · rw [sgnT_eq]
    unfold epsT
    rw [← hd1, Units.val_pow_eq_pow_val, Matrix.det_pow]
    push_cast; ring

/-- The orbit of the hole of `p`, chosen. -/
def holeIdx (hp : p.Prime) : OrbT × ℕ := (hole_orbit hp).choose

theorem holeIdx_spec (hp : p.Prime) : (∃ g : BilliardBound.W, g • repH (holeIdx hp) = cycleCls hp) ∧ ellO (holeIdx hp) = period hp ∧
    sgnT (holeIdx hp).1 ((holeIdx hp).2 + 1) = 1 := (hole_orbit hp).choose_spec

/-- **The hole's term of the trace formula of the odd waves.** For every Hilbert basis of Hecke waves of the table and every admissible
`h`, the trace formula holds (`odd_trace_formula`), its orbit term is the sum over `OrbT × ℕ` of
`sgnT · orbW · g(ellO)` (`orbTerm_eq`), and at the orbit of the hole of `p` that summand is
`lenT O / (2 sinh(ℓ(p)/2)) · g(ℓ(p))`. -/
theorem hole_trace_term (hp : p.Prime) {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}
    (hb : IsWaveBasis b ψ s lam) {h : ℝ → ℝ} (hA : Adm h) :
    (oddTraceData s).Trace Adm ∧
    HasSum (fun q : OrbT × ℕ => sgnT q.1 (q.2 + 1) * orbW q * gF h (ellO q)) (orbTerm h) ∧
    sgnT (holeIdx hp).1 ((holeIdx hp).2 + 1) * orbW (holeIdx hp) * gF h (ellO (holeIdx hp)) =
      lenT (holeIdx hp).1 / (2 * Real.sinh (period hp / 2)) * gF h (period hp) := by
  obtain ⟨-, hl, hs⟩ := holeIdx_spec hp
  refine ⟨odd_trace_formula hb, ?_, ?_⟩
  · rw [(orbTerm_eq hA).2]; exact (orbTerm_eq hA).1.hasSum
  · rw [hs, orbW, hs, hl, wtT, Real.sinh_eq]
    ring

/-! ## 3. Distinct primes, distinct holes -/

theorem pellUnit_add_inv (hp : p.Prime) : pellUnit hp + (pellUnit hp)⁻¹ = 2 * (pellSol hp).x := by
  have hs : √(p : ℝ) ^ 2 = p := sq_sqrt (Nat.cast_nonneg p)
  have hprop : ((pellSol hp).x : ℝ) ^ 2 - 4 * (p * (p + 1) ^ 2) * (pellSol hp).y ^ 2 = 1 := by
    exact_mod_cast (pellSol_prop hp).2.2
  have e : (((pellSol hp).x : ℝ) - 2 * (p + 1) * (pellSol hp).y * √p) * pellUnit hp = 1 := by
    rw [pellUnit]; linear_combination hprop - 4 * ((p : ℝ) + 1) ^ 2 * (pellSol hp).y ^ 2 * hs
  rw [← eq_inv_of_mul_eq_one_left e]
  rw [pellUnit]; ring

theorem prime_sq_class {p q A B : ℕ} (hp : p.Prime) (hq : q.Prime) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : p * A ^ 2 = q * B ^ 2) : p = q := by
  by_contra hne
  have := Fact.mk hp
  have := Fact.mk hq
  have h1 := congrArg (padicValNat p) h
  rw [padicValNat.mul hp.ne_zero (pow_ne_zero 2 hA), padicValNat.mul hq.ne_zero (pow_ne_zero 2 hB),
    padicValNat.pow A 2, padicValNat.pow B 2, padicValNat_self, padicValNat_primes hne] at h1
  omega

/-- **Distinct primes have distinct periods.** -/
theorem period_injective {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (h : period hp = period hp') : p = p' := by
  have hu : pellUnit hp = pellUnit hp' := by
    have h1 : Real.log (pellUnit hp) = Real.log (pellUnit hp') := by
      have := h; unfold period at this; linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (by linarith [one_lt_pellUnit hp]))
      (Set.mem_Ioi.2 (by linarith [one_lt_pellUnit hp'])) h1
  have hx : ((pellSol hp).x : ℝ) = (pellSol hp').x := by
    have e1 := pellUnit_add_inv hp
    have e2 := pellUnit_add_inv hp'
    rw [hu] at e1
    linarith
  have hx' : (pellSol hp).x = (pellSol hp').x := by exact_mod_cast hx
  have hz : (p : ℤ) * (((p : ℤ) + 1) * (pellSol hp).y) ^ 2 = (p' : ℤ) * (((p' : ℤ) + 1) * (pellSol hp').y) ^ 2 := by
    have e1 := (pellSol_prop hp).2.2
    have e2 := (pellSol_prop hp').2.2
    rw [hx'] at e1
    have h4 : (4 : ℤ) * ((p : ℤ) * (((p : ℤ) + 1) * (pellSol hp).y) ^ 2) =
        4 * ((p' : ℤ) * (((p' : ℤ) + 1) * (pellSol hp').y) ^ 2) := by linear_combination e2 - e1
    exact mul_left_cancel₀ (by norm_num) h4
  have e : ∀ (r : ℕ) (y : ℤ), ((r * ((r + 1) * y.natAbs) ^ 2 : ℕ) : ℤ) = (r : ℤ) * (((r : ℤ) + 1) * y) ^ 2 := by
    intro r y; push_cast; rw [mul_pow, mul_pow, sq_abs]
  have hN : p * ((p + 1) * (pellSol hp).y.natAbs) ^ 2 = p' * ((p' + 1) * (pellSol hp').y.natAbs) ^ 2 := by
    have := (e p _).trans (hz.trans (e p' _).symm)
    exact_mod_cast this
  refine prime_sq_class hp hp' ?_ ?_ hN
  · exact mul_ne_zero (by omega) (Int.natAbs_ne_zero.2 (pellSol_prop hp).2.1.ne')
  · exact mul_ne_zero (by omega) (Int.natAbs_ne_zero.2 (pellSol_prop hp').2.1.ne')

/-- The orbit of the hole of a prime. -/
def primeHole (P : Nat.Primes) : OrbT × ℕ := holeIdx P.2

theorem primeHole_injective : Function.Injective primeHole := by
  intro P P' h
  have h1 := (holeIdx_spec P.2).2.1
  have h2 := (holeIdx_spec P'.2).2.1
  have : period P.2 = period P'.2 := by
    rw [← h1, ← h2]; exact congrArg ellO h
  exact Subtype.ext (period_injective P.2 P'.2 this)

/-- **The prime holes of the trace formula.** For every admissible test function `h`, the holes of the primes are distinct terms of the
orbit sum, the term of the hole of `p` is `lenT O_p / (2 sinh(ℓ(p)/2)) · g(ℓ(p))`, and the sum of these terms over all primes converges
absolutely. -/
theorem prime_holes {h : ℝ → ℝ} (hA : Adm h) :
    Function.Injective primeHole ∧
    (∀ P : Nat.Primes, sgnT (primeHole P).1 ((primeHole P).2 + 1) * orbW (primeHole P) * gF h (ellO (primeHole P)) =
      lenT (primeHole P).1 / (2 * Real.sinh (period P.2 / 2)) * gF h (period P.2)) ∧
    Summable fun P : Nat.Primes => lenT (primeHole P).1 / (2 * Real.sinh (period P.2 / 2)) * gF h (period P.2) := by
  have hterm : ∀ P : Nat.Primes, sgnT (primeHole P).1 ((primeHole P).2 + 1) * orbW (primeHole P) *
      gF h (ellO (primeHole P)) = lenT (primeHole P).1 / (2 * Real.sinh (period P.2 / 2)) * gF h (period P.2) := by
    intro P
    obtain ⟨-, hl, hs⟩ := holeIdx_spec P.2
    have e : primeHole P = holeIdx P.2 := rfl
    rw [e, hs, orbW, hs, hl, wtT, Real.sinh_eq]
    ring
  refine ⟨primeHole_injective, hterm, ?_⟩
  have hs := ((orbTerm_eq hA).1.comp_injective primeHole_injective)
  exact hs.congr fun P => hterm P

/-! ## 4. The axis and the two clocks -/

/-- **The axis of the cycle**: the ends `±Ω₊` of the half circle on which the hole's path closes up are the roots of
`p(p + 1)² X² − 4`; the statement proves that the cycle fixes `−Ω₊` (the other end is fixed too; not stated here). -/
theorem hole_axis (hp : p.Prime) :
    (p : ℝ) * (p + 1) ^ 2 * RH.KerrComplexTime.omp (((p : ℝ) + 1) / 4) (√p / 2) ^ 2 - 4 = 0 ∧
    RH.KerrComplexTime.omp (((p : ℝ) + 1) / 4) (√p / 2) = 2 / (√p * (p + 1)) ∧
    (((pellSol hp).x : ℤ) : ℝ) * -RH.KerrComplexTime.omp (((p : ℝ) + 1) / 4) (√p / 2) + ((-(4 * (pellSol hp).y) : ℤ) : ℝ) =
      -RH.KerrComplexTime.omp (((p : ℝ) + 1) / 4) (√p / 2) * (((-(p * (p + 1) ^ 2 * (pellSol hp).y) : ℤ) : ℝ) *
        -RH.KerrComplexTime.omp (((p : ℝ) + 1) / 4) (√p / 2) + (pellSol hp).x) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  refine ⟨?_, rung_omp h1, cycle_fixes hp⟩
  have := rung_omp_sq h1
  linarith

/-- **The two clocks never agree**: no positive multiple of the hole's period is a multiple of the clock `log p` of the prime. -/
theorem hole_clock (hp : p.Prime) (m n : ℕ) (hn : 0 < n) : (n : ℝ) * period hp ≠ m * Real.log p := by
  intro h
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine period_div_log_irrational hp hp.two_le ⟨(m : ℚ) / n, ?_⟩
  push_cast
  field_simp
  linarith

/-! ## 5. The hole of `3` runs its closed geodesic twice -/

theorem not_sq_between {x k N : ℤ} (hx : 0 ≤ x) (h1 : k ^ 2 < N) (h2 : N < (k + 1) ^ 2) (_hk : 0 ≤ k) : x ^ 2 ≠ N := by
  intro h
  rcases le_or_gt x k with h3 | h3
  · nlinarith
  · have : k + 1 ≤ x := h3
    nlinarith

/-- The solution `(97, 7)` of `x² − 192 y² = 1`. -/
def sol97 : Pell.Solution₁ (4 * (((3 : ℕ) : ℤ) * (((3 : ℕ) : ℤ) + 1) ^ 2)) := Pell.Solution₁.mk 97 7 (by norm_num)

theorem sol97_fund : Pell.IsFundamental sol97 := by
  refine ⟨by simp [sol97], by simp [sol97], fun {b} hb => ?_⟩
  simp only [sol97, Pell.Solution₁.x_mk]
  by_contra hlt
  push Not at hlt
  have hpr := b.prop
  norm_num at hpr
  have hx0 : 0 ≤ b.x := by linarith
  have hy : b.y ^ 2 < 48 := by nlinarith
  have hy2 : b.y ^ 2 = 0 ∨ b.y ^ 2 = 1 ∨ b.y ^ 2 = 4 ∨ b.y ^ 2 = 9 ∨ b.y ^ 2 = 16 ∨ b.y ^ 2 = 25 ∨ b.y ^ 2 = 36 := by
    have h1 : -6 ≤ b.y := by nlinarith
    have h2 : b.y ≤ 6 := by nlinarith
    interval_cases b.y <;> simp
  rcases hy2 with h | h | h | h | h | h | h <;> rw [h] at hpr
  · nlinarith
  · exact not_sq_between (k := 13) (N := 193) hx0 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · exact not_sq_between (k := 27) (N := 769) hx0 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · exact not_sq_between (k := 41) (N := 1729) hx0 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · exact not_sq_between (k := 55) (N := 3073) hx0 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · exact not_sq_between (k := 69) (N := 4801) hx0 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · exact not_sq_between (k := 83) (N := 6913) hx0 (by norm_num) (by norm_num) (by norm_num) (by linarith)

/-- **The fundamental solution for `p = 3` is `(97, 7)`.** -/
theorem pell_three : (pellSol Nat.prime_three).x = 97 ∧ (pellSol Nat.prime_three).y = 7 := by
  have h := Pell.IsFundamental.subsingleton (pellSol_fund Nat.prime_three) sol97_fund
  rw [h]; exact ⟨rfl, rfl⟩

/-- `δ = (7, −2; −24, 7)`. -/
def deltaMat : G2 := gl 7 (-2) (-24) 7 (by norm_num)

/-- The element `δ` of the table's group. -/
def delta : BilliardBound.W := wr deltaMat

/-- **The cycle of the hole of `3` is not primitive**: it is `δ²` with `δ = (7, −2; −24, 7)`, an element of sign `1` of `W` other than
the identity, of trace `14`; the period `ℓ(3) = 2 arcosh 97 = 4 arcosh 7` is twice the length `2 arcosh 7` of `δ`'s closed geodesic. -/
theorem not_primitive_three :
    cycle Nat.prime_three = delta ^ 2 ∧ delta ≠ 1 ∧ chi delta = 1 ∧ deltaMat.val.trace = 14 ∧
    period Nat.prime_three = 2 * (2 * Real.arcosh 7) := by
  obtain ⟨hx, hy⟩ := pell_three
  have hsq : cycleMat Nat.prime_three = deltaMat ^ 2 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, cycleMat, deltaMat, gl_val, gl_val, hx, hy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cycle_eq_wr, hsq, map_pow]; rfl
  · intro h
    have h1 : wr deltaMat = wr 1 := by rw [map_one]; exact h
    rcases wr_eq h1 with h2 | h2
    · have := congrArg (fun A : G2 => A.val 0 1) h2
      simp [deltaMat, gl_val] at this
    · have := congrArg (fun A : G2 => A.val 0 1) h2
      simp [deltaMat, gl_val] at this
  · rw [delta, chi_wr, deltaMat, gl_val, Matrix.det_fin_two_of]; norm_num
  · rw [deltaMat, gl_val, Matrix.trace_fin_two_of]; norm_num
  · rw [period_eq_arcosh, hx]
    have h7 : Real.cosh (2 * Real.arcosh 7) = 97 := by
      rw [Real.cosh_two_mul, Real.sinh_sq, Real.cosh_arcosh (by norm_num)]; norm_num
    have h0 : 0 ≤ 2 * Real.arcosh 7 := by have := Real.arcosh_nonneg (by norm_num : (1 : ℝ) ≤ 7); linarith
    rw [show ((97 : ℤ) : ℝ) = 97 by norm_num, ← h7, Real.arcosh_cosh h0]

end RH.TorusJoins

#print axioms RH.TorusJoins.cycle_mem
#print axioms RH.TorusJoins.hole_orbit
#print axioms RH.TorusJoins.hole_trace_term
#print axioms RH.TorusJoins.period_injective
#print axioms RH.TorusJoins.prime_holes
#print axioms RH.TorusJoins.hole_axis
#print axioms RH.TorusJoins.hole_clock
#print axioms RH.TorusJoins.pell_three
#print axioms RH.TorusJoins.not_primitive_three
