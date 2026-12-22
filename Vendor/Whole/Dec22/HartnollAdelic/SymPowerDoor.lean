import Vendor.Whole.Dec22.HartnollAdelic.TowerBound
import Vendor.Whole.Dec22.HartnollAdelic.UnterbergerTower

/-!
# Ramanujan for the wave is the trivial bound on every symmetric power

At a prime `p` the wave's normalised eigenvalue `μ = λ_p/√p` has Satake parameters `α, β` with `α + β = μ`, `αβ = 1`
(`exists_satake`). The `k`-th symmetric power of the wave has at `p` the parameters `α^{k−j}β^j`, `j ≤ k`, and trace
`symTrace α β k`, which is the wave's normalised Hecke tower (`towerC_eq_symTrace`; the spin-`k/2` character of
`RH.BerryPhase.heckeTower`, `RH.BoostRotation.su2Char`).

* `SymTrivial p α β k`: every parameter of the `k`-th symmetric power is at most `√p`. This is the bound of Jacquet–Shalika
  for a cusp form on `GL_{k+1}`, so it holds when the `k`-th symmetric power of the wave is such a form; for Maaß forms that is
  known for `k ≤ 4` (Gelbart–Jacquet, Kim–Shahidi, Kim).
* `symTrivial_pow`: at one `k` it gives `|α|^k, |β|^k ≤ √p`, the exponent `1/(2k)`.
* `ramanujan_iff_symTrivial` (Langlands' argument): `λ² ≤ 4p` exactly when `SymTrivial p α β k` holds for every `k`.
* `symTrivial_one`: `|λ| ≤ p + 1` gives `SymTrivial p α β 1`; so on the wave the first symmetric power is proved
  (`RH.BilliardBound.exists_hecke_wave_bound`).
* `unterberger84_iff_symTrivial`: on an eigenfunction decaying along the boost, Unterberger's weak Theorem 8.4 is the same
  as the trivial bound on every symmetric power.
* `wave_sym_door`: all of it on Hartnoll–Yang's wave.

On the proof path: the finite places of `RH.Glue.wave_adelic` need `λ_p² < 4p`. This door names their input as the trivial
bound on every symmetric power of the wave, the first of which is proved here.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open UpperHalfPlane

/-! ## 1. Satake parameters and symmetric powers -/

/-- **Satake parameters** of a real `μ`: `α + β = μ`, `αβ = 1`. -/
theorem exists_satake (μ : ℝ) : ∃ α β : ℂ, α + β = μ ∧ α * β = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self ((μ : ℂ) ^ 2 - 4)
  refine ⟨((μ : ℂ) + z) / 2, ((μ : ℂ) - z) / 2, by ring, ?_⟩
  linear_combination (1 / 4 : ℂ) * hz

/-- The trace of the `k`-th symmetric power: `∑_{j ≤ k} α^{k−j}β^j`. -/
noncomputable def symTrace (α β : ℂ) (k : ℕ) : ℂ := ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j

theorem symTrace_succ (α β : ℂ) (k : ℕ) : symTrace α β (k + 1) = α * symTrace α β k + β ^ (k + 1) := by
  unfold symTrace
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
  ring

theorem symTrace_succ_succ (α β : ℂ) (k : ℕ) :
    symTrace α β (k + 2) = (α + β) * symTrace α β (k + 1) - α * β * symTrace α β k := by
  show symTrace α β (k + 1 + 1) = _
  rw [symTrace_succ α β (k + 1), symTrace_succ α β k]
  ring

/-- **The tower is the trace of the symmetric powers**: with `α + β = λ/√p`, `αβ = 1`, `c_k = symTrace α β k`. -/
theorem towerC_eq_symTrace (p : ℕ) [Fact p.Prime] (lam : ℝ) {α β : ℂ}
    (hs : α + β = ((lam / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) (k : ℕ) :
    ((towerC p lam k : ℝ) : ℂ) = symTrace α β k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [towerC_zero, symTrace]
    | 1, _ =>
      rw [towerC_one, ← hs]
      simp [symTrace, Finset.sum_range_succ]
    | k + 2, ih =>
      rw [towerC_succ_succ, symTrace_succ_succ, hm, one_mul, ← ih (k + 1) (by omega), ← ih k (by omega), hs]
      push_cast
      ring

/-! ## 2. The trivial bound on a symmetric power -/

/-- **The trivial bound on the `k`-th symmetric power at `p`**: every parameter `α^{k−j}β^j` is at most `√p`. -/
def SymTrivial (p : ℕ) (α β : ℂ) (k : ℕ) : Prop := ∀ j ≤ k, ‖α ^ (k - j) * β ^ j‖ ≤ √(p : ℝ)

/-- At one `k` it bounds the parameters by `p^{1/(2k)}`: `|α|^k, |β|^k ≤ √p`. -/
theorem symTrivial_pow {p : ℕ} {α β : ℂ} {k : ℕ} (h : SymTrivial p α β k) :
    ‖α‖ ^ k ≤ √(p : ℝ) ∧ ‖β‖ ^ k ≤ √(p : ℝ) := by
  constructor
  · have := h 0 (Nat.zero_le _)
    simpa [norm_pow] using this
  · have := h k le_rfl
    simpa [norm_pow] using this

/-- The parameters of a real `μ` are on the unit circle or real. -/
theorem satake_cases {μ : ℝ} {α β : ℂ} (hs : α + β = μ) (hm : α * β = 1) :
    (‖α‖ = 1 ∧ ‖β‖ = 1) ∨ (α.im = 0 ∧ β.im = 0) := by
  have hβ : β = μ - α := by rw [← hs]; ring
  have hβim : β.im = -α.im := by rw [hβ]; simp
  have hβre : β.re = μ - α.re := by rw [hβ]; simp
  have him : α.re * β.im + α.im * β.re = 0 := by
    have := congrArg Complex.im hm
    simpa [Complex.mul_im] using this
  have hre : α.re * β.re - α.im * β.im = 1 := by
    have := congrArg Complex.re hm
    simpa [Complex.mul_re] using this
  rw [hβim, hβre] at him hre
  have h1 : α.im * (μ - 2 * α.re) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h | h
  · right; exact ⟨h, by rw [hβim, h, neg_zero]⟩
  · left
    have hμ : μ = 2 * α.re := by linarith
    rw [hμ] at hre
    have hsq : ‖α‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      linear_combination hre
    have ha : ‖α‖ = 1 := by
      have := norm_nonneg α
      nlinarith
    refine ⟨ha, ?_⟩
    have := congrArg norm hm
    rw [norm_mul, ha, one_mul, norm_one] at this
    exact this

/-- If `μ² ≤ 4` the parameters are on the unit circle. -/
theorem norm_satake_of_sq_le {μ : ℝ} {α β : ℂ} (hs : α + β = μ) (hm : α * β = 1) (h : μ ^ 2 ≤ 4) :
    ‖α‖ = 1 ∧ ‖β‖ = 1 := by
  rcases satake_cases hs hm with h1 | ⟨ha, hb⟩
  · exact h1
  · have hs' : α.re + β.re = μ := by simpa using congrArg Complex.re hs
    have hm' : α.re * β.re = 1 := by
      have := congrArg Complex.re hm
      simpa [Complex.mul_re, ha, hb] using this
    have hd : (α.re - β.re) ^ 2 ≤ 0 := by
      have e : (α.re - β.re) ^ 2 = (α.re + β.re) ^ 2 - 4 * (α.re * β.re) := by ring
      rw [e, hs', hm']
      linarith
    have hd0 : α.re - β.re = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _))
    have hxy : α.re = β.re := by linarith
    have hx : α.re ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [hxy]; exact hm'
    have hy : β.re ^ 2 = 1 := by rw [← hxy]; exact hx
    have ea : α = (α.re : ℂ) := Complex.ext rfl (by simp [ha])
    have eb : β = (β.re : ℂ) := Complex.ext rfl (by simp [hb])
    constructor
    · rw [ea, Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hx, Real.sqrt_one]
    · rw [eb, Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hy, Real.sqrt_one]

/-- **Langlands' argument**: with `α + β = λ/√p`, `αβ = 1`, `λ² ≤ 4p` exactly when the trivial bound holds on every
symmetric power. -/
theorem ramanujan_iff_symTrivial (p : ℕ) [Fact p.Prime] {lam : ℝ} {α β : ℂ}
    (hs : α + β = ((lam / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) :
    lam ^ 2 ≤ 4 * p ↔ ∀ k, SymTrivial p α β k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsq : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hs1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hlam : lam = lam / √(p : ℝ) * √(p : ℝ) := by field_simp
  constructor
  · intro h k j _
    have hμ : (lam / √(p : ℝ)) ^ 2 ≤ 4 := by
      rw [div_pow, hss, div_le_iff₀ hp0]; linarith
    obtain ⟨ha, hb⟩ := norm_satake_of_sq_le hs hm hμ
    rw [norm_mul, norm_pow, norm_pow, ha, hb, one_pow, one_pow, one_mul]
    exact hs1
  · intro h
    have hα : ‖α‖ ≤ 1 := by
      by_contra hc
      push Not at hc
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (√(p : ℝ)) hc
      exact absurd (symTrivial_pow (h k)).1 (not_le.2 hk)
    have hβ : ‖β‖ ≤ 1 := by
      by_contra hc
      push Not at hc
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (√(p : ℝ)) hc
      exact absurd (symTrivial_pow (h k)).2 (not_le.2 hk)
    have hμ : |lam / √(p : ℝ)| ≤ 2 := by
      have := norm_add_le α β
      rw [hs, Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    have h2 : (lam / √(p : ℝ)) ^ 2 ≤ 4 := by
      have := sq_abs (lam / √(p : ℝ))
      nlinarith [abs_nonneg (lam / √(p : ℝ))]
    rw [div_pow, hss, div_le_iff₀ hp0] at h2
    linarith

/-- **The first symmetric power from Hecke's trivial bound**: `|λ| ≤ p + 1` gives `SymTrivial p α β 1`. -/
theorem symTrivial_one (p : ℕ) [Fact p.Prime] {lam : ℝ} {α β : ℂ}
    (hs : α + β = ((lam / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) (h : |lam| ≤ p + 1) : SymTrivial p α β 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsq : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hs1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  -- `|α|, |β| ≤ √p`
  have key : ‖α‖ ≤ √(p : ℝ) ∧ ‖β‖ ≤ √(p : ℝ) := by
    rcases satake_cases hs hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]; exact ⟨hs1, hs1⟩
    · set x := α.re with hxdef
      set y := β.re with hydef
      set P : ℝ := (p : ℝ) with hP
      have hP1 : (1 : ℝ) ≤ P := by rw [hP]; exact_mod_cast (Fact.out : p.Prime).one_lt.le
      have hs' : x + y = lam / √P := by simpa using congrArg Complex.re hs
      have hm' : x * y = 1 := by
        have := congrArg Complex.re hm
        simpa [Complex.mul_re, ha, hb] using this
      have hsum : (x + y) ^ 2 * P ≤ (P + 1) ^ 2 := by
        rw [hs', div_pow, hss, div_mul_cancel₀ _ hp0.ne']
        exact sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
      have hxy2 : x ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, hm', one_pow]
      have hD : (x ^ 2 + y ^ 2) * P - (P ^ 2 + 1) ≤ 0 := by
        have e : (x + y) ^ 2 * P = (x ^ 2 + y ^ 2) * P + 2 * (x * y) * P := by ring
        rw [e, hm'] at hsum
        nlinarith
      have hx4 : (P * x ^ 2 - 1) * (x ^ 2 - P) ≤ 0 := by
        have e : (P * x ^ 2 - 1) * (x ^ 2 - P) = x ^ 2 * ((x ^ 2 + y ^ 2) * P - (P ^ 2 + 1)) + P * (1 - x ^ 2 * y ^ 2) := by
          ring
        rw [e, hxy2, sub_self, mul_zero, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hD
      have hy4 : (P * y ^ 2 - 1) * (y ^ 2 - P) ≤ 0 := by
        have e : (P * y ^ 2 - 1) * (y ^ 2 - P) = y ^ 2 * ((x ^ 2 + y ^ 2) * P - (P ^ 2 + 1)) + P * (1 - x ^ 2 * y ^ 2) := by
          ring
        rw [e, hxy2, sub_self, mul_zero, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hD
      have hx2 : x ^ 2 ≤ P := by
        by_contra hc
        push Not at hc
        nlinarith [mul_pos (by nlinarith : (0 : ℝ) < P * x ^ 2 - 1) (by linarith : (0 : ℝ) < x ^ 2 - P)]
      have hy2 : y ^ 2 ≤ P := by
        by_contra hc
        push Not at hc
        nlinarith [mul_pos (by nlinarith : (0 : ℝ) < P * y ^ 2 - 1) (by linarith : (0 : ℝ) < y ^ 2 - P)]
      have ea : α = (x : ℂ) := Complex.ext rfl (by simp [ha])
      have eb : β = (y : ℂ) := Complex.ext rfl (by simp [hb])
      constructor
      · rw [ea, Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hx2
      · rw [eb, Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hy2
  intro j hj
  interval_cases j
  · simpa [norm_pow] using key.1
  · simpa [norm_pow] using key.2

/-! ## 3. The door on the wave -/

/-- **Unterberger's weak Theorem 8.4 is the trivial bound on every symmetric power**, on an eigenfunction of period one
that decays along the boost at a point where it is nonzero. -/
theorem unterberger84_iff_symTrivial (p : ℕ) [Fact p.Prime] {F : ℍ → ℂ} (hF : Per F) {lam : ℝ}
    (hT : ∀ z, heckeOp p F z = lam * F z) {z₀ : ℍ} (h0 : F z₀ ≠ 0) (hD : BoostDecay p F z₀) {α β : ℂ}
    (hs : α + β = ((lam / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) :
    Unterberger84 p F z₀ ↔ ∀ k, SymTrivial p α β k :=
  (unterberger84_iff p hF hT h0 hD).trans (ramanujan_iff_symTrivial p hs hm)

/-- **The symmetric-power door on Hartnoll–Yang's wave**: at every prime the wave has Satake parameters whose symmetric
powers have traces equal to its Hecke tower; the first symmetric power obeys the trivial bound; and `λ_p² ≤ 4p` exactly when
every symmetric power does. -/
theorem wave_sym_door : ∃ (ψ : ℂ → ℂ) (lam : ℕ → ℂ),
    (∀ p : ℕ, p.Prime → ∀ z : ℍ, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ α β : ℂ, α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ) ∧ α * β = 1 ∧
      (∀ k, ((towerC p (lam p).re k : ℝ) : ℂ) = symTrace α β k) ∧ SymTrivial p α β 1 ∧
      ((lam p).re ^ 2 ≤ 4 * p ↔ ∀ k, SymTrivial p α β k) := by
  obtain ⟨ψ, -, lam, -, -, -, -, -, -, -, -, -, hp, hreal, hbd⟩ := exists_hecke_wave_bound
  refine ⟨ψ, lam, hp, hreal, fun p _ => ?_⟩
  obtain ⟨α, β, hs, hm⟩ := exists_satake ((lam p).re / √(p : ℝ))
  have hpr : p.Prime := Fact.out
  have h1 : |(lam p).re| ≤ (p : ℝ) + 1 := (Complex.abs_re_le_norm _).trans (hbd p hpr)
  exact ⟨α, β, hs, hm, towerC_eq_symTrace p _ hs hm, symTrivial_one p hs hm h1, ramanujan_iff_symTrivial p hs hm⟩

end RH.BilliardBound
