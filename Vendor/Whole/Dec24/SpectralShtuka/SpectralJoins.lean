import Vendor.Whole.Dec24.SpectralShtuka.SpectralInversion
import Vendor.Whole.Dec14.BealBridge.BealBridge
import Vendor.Whole.Dec19.MordellWeil.RankDoor
import Theorems.Thm_RH_Shot_heckePoly_zero_re_eq_half

/-!
# SpectralJoins: Beal's spectral data joined to the critical line, the Frey curve, abc and BSD

Three joins of `RH.SpectralShtuka` to rows of the tree (Tom: "okqy keep chsing and conneting to other things we have").

* **Beal's conjugation branch is the critical line.** Beal's `inverseStable` asks an embedding moving `w` to invert the
  ratios; complex conjugation moves `i`, the square shape's root. For a Satake pair `α + β = a`, `αβ = p` (`a` real,
  `p > 0`), conjugation inverts `α/β` exactly when `a² ≤ 4p` (`conj_inv_ratio_iff`; the roots are then conjugate,
  `conj_eq_of_le`), and at `p > 1` exactly when every zero of the local Hecke factor
  `1 − a p^{−s} + p p^{−2s} = (1 − α p^{−s})(1 − β p^{−s})` (`heckePoly_eq_mul`) lies on `Re s = ½`
  (`conj_inv_ratio_iff_local_rh`, through the tree's `RH.Shot.heckePoly_zero_re_eq_half` for `a² < 4p`). Ihara's form
  `|u|² = 1/p` of the same condition, `u = p^{−s}`, is `Re s = ½` (`normSq_cpow_iff`); the Ihara factor `2u² − λu + 1` is
  the factor at `p = 2` (`ihara_factor`).
* **Beal's height sum at the Frey discriminant is the Frey modification.** For `A + B = C`, at `x = (16(ABC)², 0)`,
  `Σ_v weight_v δ_v(x)` is the change of degree of the tree's Frey modification `Δℤ ⊆ ℤ` (`sum_delta_frey`), which
  `freyMod_eq_gcdMod` identifies with the saturation modification. So abc bounds it by
  `(6 + ε) Σ_{p ∣ ABC} log p + log K` (`delta_frey_szpiro`, from `RH.AbsoluteShtuka.frey_szpiro_legs`), for perfect
  powers it is at least `6 Σ_{p ∣ ABC} log p`, and Beal leaves no coprime such triple (`delta_frey_beal`, from
  `RH.BealBridge.freyMod_on_szpiro_line`, `beal_freyMod`).
* **Beal's heights make any representative give the abc and BSD heights.** For integers `a`, `b ≠ 0`:
  `h(a/b) = log max(|a|, |b|) − Σ_v weight_v δ_v(a, b)` (`logHeight₁_eq_sub_delta`): the height of `a/b` is the
  archimedean size of the representative minus Beal's finite heights. It is Alpöge's abc height `absoluteLogHeight`
  (`absoluteLogHeight_eq_sub_delta`) and the naive height of a rational point of `y² = x³ + Ax + B` on the BSD row
  (`naiveHeight_eq_sub_delta`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.AbsoluteShtuka OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith Complex ComplexConjugate

/-! ## 16. Beal's conjugation branch is the critical line -/

section CriticalLine

/-- Conjugation fixes or exchanges a Satake pair with real coefficients. -/
theorem conj_root_of_real {a p : ℝ} {α β : ℂ} (hs : α + β = a) (hpr : α * β = p) : conj α = α ∨ conj α = β := by
  have hs' : conj α + conj β = a := by rw [← map_add, hs, Complex.conj_ofReal]
  have hp' : conj α * conj β = p := by rw [← map_mul, hpr, Complex.conj_ofReal]
  have hq : (conj α - α) * (conj α - β) = 0 := by
    linear_combination (-(conj α)) * hs + hpr + (conj α) * hs' - hp'
  rcases mul_eq_zero.1 hq with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- **Within the Ramanujan bound the pair is conjugate**: `a² ≤ 4p` gives `conj α = β`. -/
theorem conj_eq_of_le {a p : ℝ} {α β : ℂ} (hs : α + β = a) (hpr : α * β = p) (hle : a ^ 2 ≤ 4 * p) :
    conj α = β := by
  rcases conj_root_of_real hs hpr with h | h
  · have him : α.im = 0 := Complex.conj_eq_iff_im.1 h
    have hβim : β.im = 0 := by
      have := congrArg Complex.im hs
      simp [him] at this
      linarith
    have hd : (α - β) ^ 2 = (a : ℂ) ^ 2 - 4 * p := by
      rw [show (α - β) ^ 2 = (α + β) ^ 2 - 4 * (α * β) by ring, hs, hpr]
    have hre := congrArg Complex.re hd
    have hsq : ((α - β) ^ 2).re = (α.re - β.re) ^ 2 := by
      simp [sq, Complex.mul_re, him, hβim]
    rw [hsq] at hre
    have hre' : ((a : ℂ) ^ 2 - 4 * (p : ℂ)).re = a ^ 2 - 4 * p := by
      simp [sq, Complex.mul_re]
    rw [hre'] at hre
    have h0 : α.re - β.re = 0 := by nlinarith [sq_nonneg (α.re - β.re)]
    have hαβ : α = β := Complex.ext (by linarith) (by rw [him, hβim])
    rw [h, hαβ]
  · exact h

/-- **Conjugation inverts the Satake ratio exactly within the Ramanujan bound.** -/
theorem conj_inv_ratio_iff {a p : ℝ} (hp : 0 < p) {α β : ℂ} (hs : α + β = a) (hpr : α * β = p) :
    conj (α / β) = (α / β)⁻¹ ↔ a ^ 2 ≤ 4 * p := by
  have hαβ : α * β ≠ 0 := by rw [hpr]; exact_mod_cast hp.ne'
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hαβ
  constructor
  · intro h
    have h1 : conj (α / β) * (α / β) = 1 := by rw [h, inv_mul_cancel₀ (div_ne_zero hα hβ)]
    have hns : Complex.normSq (α / β) = 1 := by
      have e := Complex.normSq_eq_conj_mul_self (z := α / β)
      rw [h1] at e
      exact_mod_cast e
    rw [Complex.normSq_eq_norm_sq] at hns
    have hn : ‖α / β‖ = 1 := by nlinarith [norm_nonneg (α / β)]
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hβ)] at hn
    have hprod : ‖α‖ * ‖β‖ = p := by rw [← norm_mul, hpr, Complex.norm_real, Real.norm_of_nonneg hp.le]
    have hsum : |a| ≤ ‖α‖ + ‖β‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hs]
      exact norm_add_le α β
    rw [hn] at hsum hprod
    nlinarith [abs_nonneg a, sq_abs a, norm_nonneg β]
  · intro hle
    have h1 := conj_eq_of_le hs hpr hle
    have h2 : conj β = α := by rw [← h1, Complex.conj_conj]
    rw [map_div₀, h1, h2, inv_div]

/-- The local Hecke factor is `(1 − α p^{−s})(1 − β p^{−s})`. -/
theorem heckePoly_eq_mul {a : ℝ} {p : ℕ} {α β : ℂ} (hs : α + β = a) (hpr : α * β = p) (s : ℂ) :
    RH.PhotonRenorm.heckePoly a p s = (1 - α * (p : ℂ) ^ (-s)) * (1 - β * (p : ℂ) ^ (-s)) := by
  rw [RH.PhotonRenorm.heckePoly]
  linear_combination ((p : ℂ) ^ (-s)) * hs - ((p : ℂ) ^ (-s)) ^ 2 * hpr

/-- **`|p^{−s}|² = 1/p` is `Re s = ½`**: Ihara's form of the critical line. -/
theorem normSq_cpow_iff {p : ℕ} (hp : 1 < p) (s : ℂ) : ‖(p : ℂ) ^ (-s)‖ ^ 2 = (p : ℝ)⁻¹ ↔ s.re = 1 / 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have e1 : ‖(p : ℂ) ^ (-s)‖ ^ 2 = Real.exp (2 * (Real.log p * (-s.re))) := by
    rw [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hp), Real.rpow_def_of_pos hp0, Complex.neg_re, sq,
      ← Real.exp_add]
    ring_nf
  have e2 : (p : ℝ)⁻¹ = Real.exp (-Real.log p) := by rw [Real.exp_neg, Real.exp_log hp0]
  rw [e1, e2, Real.exp_eq_exp]
  constructor
  · intro h
    have h' : Real.log p * (2 * s.re) = Real.log p * 1 := by linarith
    have := mul_left_cancel₀ hlog.ne' h'
    linarith
  · intro h
    rw [h]
    ring

/-- A zero of the local Hecke factor is `p^{−s} = 1/α` or `1/β`. -/
theorem norm_cpow_of_zero {a : ℝ} {p : ℕ} {α β : ℂ} (hs : α + β = a) (hpr : α * β = p) {s : ℂ}
    (hz : RH.PhotonRenorm.heckePoly a p s = 0) :
    (p : ℂ) ^ (-s) = α⁻¹ ∨ (p : ℂ) ^ (-s) = β⁻¹ := by
  rw [heckePoly_eq_mul hs hpr] at hz
  rcases mul_eq_zero.1 hz with h | h
  · exact Or.inl (eq_inv_of_mul_eq_one_left (by linear_combination -h))
  · exact Or.inr (eq_inv_of_mul_eq_one_left (by linear_combination -h))

/-- **Beal's conjugation branch is the local Riemann hypothesis.** For a Satake pair `α + β = a`, `αβ = p` at `p > 1`,
complex conjugation, which moves `i`, the root of Beal's square shape, inverts the ratio `α/β` exactly when every zero of
the local Hecke factor `1 − a p^{−s} + p p^{−2s}` lies on `Re s = ½`. Within `a² < 4p` it is the tree's
`RH.Shot.heckePoly_zero_re_eq_half`. -/
theorem conj_inv_ratio_iff_local_rh {a : ℝ} {p : ℕ} (hp : 1 < p) {α β : ℂ} (hs : α + β = a) (hpr : α * β = p) :
    conj (α / β) = (α / β)⁻¹ ↔ ∀ s : ℂ, RH.PhotonRenorm.heckePoly a p s = 0 → s.re = 1 / 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  have hpr' : α * β = ((p : ℝ) : ℂ) := by rw [hpr]; push_cast; rfl
  have hαβ : α * β ≠ 0 := by rw [hpr]; exact_mod_cast (zero_lt_one.trans hp).ne'
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hαβ
  rw [conj_inv_ratio_iff hp0 hs hpr']
  constructor
  · intro hle s hz
    rcases hle.lt_or_eq with hlt | heq
    · exact RH.Shot.heckePoly_zero_re_eq_half a p hp hlt s hz
    · -- on the bound: `|α| = |β| = √p`
      have hc := conj_eq_of_le hs hpr' hle
      have hnorm : ‖α‖ = ‖β‖ := by rw [← hc, Complex.norm_conj]
      have hprod : ‖α‖ * ‖β‖ = p := by rw [← norm_mul, hpr, Complex.norm_natCast]
      have hsq : ∀ γ : ℂ, ‖γ‖ = ‖α‖ → ‖γ⁻¹‖ ^ 2 = (p : ℝ)⁻¹ := fun γ hγ => by
        rw [norm_inv, inv_pow, hγ, sq, hprod.symm.trans (by rw [hnorm])]
        rw [← hnorm]
      rw [← normSq_cpow_iff hp]
      rcases norm_cpow_of_zero hs hpr hz with h | h
      · rw [h]; exact hsq α rfl
      · rw [h]; exact hsq β hnorm.symm
  · intro hall
    by_contra hgt
    push Not at hgt
    -- off the bound the pair is real
    rcases conj_root_of_real hs hpr' with hreal | hc
    · have him : α.im = 0 := Complex.conj_eq_iff_im.1 hreal
      set s0 : ℂ := -Complex.log α⁻¹ / (Real.log p : ℂ) with hs0
      have hlog : (0 : ℝ) < Real.log p := Real.log_pos (by exact_mod_cast hp)
      have hlogC : (Real.log p : ℂ) ≠ 0 := by exact_mod_cast hlog.ne'
      have hcp : (p : ℂ) ^ (-s0) = α⁻¹ := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (zero_lt_one.trans hp).ne'), ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hp0.le, hs0, neg_div, neg_neg, mul_div_cancel₀ _ hlogC,
          Complex.exp_log (inv_ne_zero hα)]
      have hz : RH.PhotonRenorm.heckePoly a p s0 = 0 := by
        rw [heckePoly_eq_mul hs hpr, hcp, mul_inv_cancel₀ hα, sub_self, zero_mul]
      have hre := hall s0 hz
      have hre' : s0.re = Real.log ‖α‖ / Real.log p := by
        rw [hs0, Complex.div_ofReal_re, Complex.neg_re, Complex.log_re, norm_inv, Real.log_inv, neg_neg]
      rw [hre'] at hre
      have hn : Real.log ‖α‖ = Real.log (Real.sqrt p) := by
        rw [Real.log_sqrt hp0.le]
        field_simp at hre
        linarith
      have hα2 : ‖α‖ = Real.sqrt p :=
        Real.log_injOn_pos (Set.mem_Ioi.2 (norm_pos_iff.2 hα)) (Set.mem_Ioi.2 (Real.sqrt_pos.2 hp0)) hn
      -- `α` real with `|α| = √p`: `α² = p`, so `β = α` and `a² = 4p`
      have hαr : α = (α.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have hsq : α.re ^ 2 = p := by
        have h1 : ‖α‖ = |α.re| := by rw [hαr, Complex.norm_real, Real.norm_eq_abs]; simp
        rw [h1] at hα2
        rw [← sq_abs, hα2, Real.sq_sqrt hp0.le]
      have hαsq : α * α = p := by
        rw [hαr]
        rw [← sq]
        exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hsq
      have hβα : β = α := mul_left_cancel₀ hα (hpr.trans hαsq.symm)
      have ha : (a : ℂ) ^ 2 = 4 * ((p : ℝ) : ℂ) := by
        rw [← hs, hβα]
        push_cast
        linear_combination 4 * hαsq
      have : a ^ 2 = 4 * p := by exact_mod_cast ha
      linarith
    · have := conj_inv_ratio_iff hp0 hs hpr'
      have hinv : conj (α / β) = (α / β)⁻¹ := by
        have h2 : conj β = α := by rw [← hc, Complex.conj_conj]
        rw [map_div₀, hc, h2, inv_div]
      linarith [this.1 hinv]

/-- The Ihara factor `2u² − λu + 1`, `u = 2^{−s}`, is the local Hecke factor at `p = 2`. -/
theorem ihara_factor (lam : ℝ) (s : ℂ) :
    RH.PhotonRenorm.heckePoly lam 2 s = 2 * ((2 : ℂ) ^ (-s)) ^ 2 - lam * (2 : ℂ) ^ (-s) + 1 := by
  rw [RH.PhotonRenorm.heckePoly]
  push_cast
  ring

end CriticalLine

/-! ## 17. Beal's height sum at the Frey discriminant is the Frey modification -/

section Frey

/-- The vector `(16(ABC)², 0)`. -/
def freyVec (A B C : ℕ) : Fin 2 → ℤ := ![((16 * (A * B * C) ^ 2 : ℕ) : ℤ), 0]

variable {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (h : A + B = C)
include hA hB h

theorem freyVec_ne_zero : freyVec A B C ≠ 0 := by
  intro h0
  have := congrFun h0 0
  simp only [freyVec, Matrix.cons_val_zero, Pi.zero_apply] at this
  have hd : 16 * (A * B * C) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (abc_ne_zero hA hB h))
  exact hd (by exact_mod_cast this)

omit hA hB h in
theorem gcd_freyVec : Int.gcd (freyVec A B C 0) (freyVec A B C 1) = 16 * (A * B * C) ^ 2 := by
  simp only [freyVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Int.gcd_zero_right, Int.natAbs_natCast]

/-- **The Frey modification is the saturation modification of `(16(ABC)², 0)`.** -/
theorem freyMod_eq_gcdMod :
    freyMod A B C hA hB h = gcdMod (gcd_ne_zero_of_ne_zero (freyVec_ne_zero hA hB h)) := by
  have hg : Int.gcd (freyVec A B C 0) (freyVec A B C 1) = 16 * (A * B * C) ^ 2 := gcd_freyVec
  unfold freyMod gcdMod
  congr 1
  · rw [hg]
  · rw [hg, primeFactors_disc h (abc_ne_zero hA hB h)]

/-- **Beal's height sum at the Frey discriminant is the Frey modification's change of degree.** -/
theorem sum_delta_frey :
    ∑ᶠ v : FinPlace ℚ, v.place.weight * Spectral.delta v (fun i => ((freyVec A B C i : ℤ) : ℚ)) =
      (freyMod A B C hA hB h).degChange := by
  rw [sum_delta_rat (freyVec_ne_zero hA hB h), freyMod_eq_gcdMod hA hB h]

end Frey

/-- **abc bounds Beal's height sum at the Frey discriminant**: for `ε > 0` there is `K` with
`Σ_v weight_v δ_v(16(ABC)², 0) ≤ (6 + ε) Σ_{p ∣ ABC} log p + log K` for every coprime `A + B = C`. -/
theorem delta_frey_szpiro (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ A B C : ℕ, 0 < A → 0 < B → Nat.Coprime A B → A + B = C →
      ∑ᶠ v : FinPlace ℚ, v.place.weight * Spectral.delta v (fun i => ((freyVec A B C i : ℤ) : ℚ)) ≤
        (6 + ε) * ∑ p ∈ (A * B * C).primeFactors, Real.log p + Real.log K := by
  obtain ⟨K, hK, hb⟩ := frey_szpiro_legs ε hε
  refine ⟨K, hK, fun A B C hA hB hAB h => ?_⟩
  rw [sum_delta_frey hA hB h]
  exact hb A B C hA hB hAB h

/-- **Szpiro's line and Beal on the height sum**: for `A`, `B`, `C` perfect powers with exponents at least three,
`Σ_v weight_v δ_v(16(ABC)², 0) ≥ 6 Σ_{p ∣ ABC} log p`, and by Beal no such triple is coprime. -/
theorem delta_frey_beal {A B C x y z i j k : ℕ} (hA : 0 < A) (hB : 0 < B) (h : A + B = C)
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k) (hxA : A = x ^ i) (hyB : B = y ^ j) (hzC : C = z ^ k) :
    6 * ∑ p ∈ (A * B * C).primeFactors, Real.log p ≤
        ∑ᶠ v : FinPlace ℚ, v.place.weight * Spectral.delta v (fun i => ((freyVec A B C i : ℤ) : ℚ)) ∧
      (Nat.Coprime A B → False) := by
  rw [sum_delta_frey hA hB h]
  exact ⟨RH.BealBridge.freyMod_on_szpiro_line hA hB h hi hj hk hxA hyB hzC,
    fun hAB => RH.BealBridge.beal_freyMod hA hB h hi hj hk hxA hyB hzC hAB⟩

/-! ## 18. Beal's heights make any representative give the abc and BSD heights -/

section Heights

/-- **The height of `a/b` is the size of any representative minus Beal's finite heights**:
`h(a/b) = log max(|a|, |b|) − Σ_v weight_v δ_v(a, b)`. -/
theorem logHeight₁_eq_sub_delta {a b : ℤ} (hb : b ≠ 0) :
    Height.logHeight₁ ((a : ℚ) / b) = Real.log (max a.natAbs b.natAbs : ℕ) -
      ∑ᶠ v : FinPlace ℚ, v.place.weight * Spectral.delta v (fun i => ((![a, b] i : ℤ) : ℚ)) := by
  set q : ℚ := (a : ℚ) / b with hq
  have hx : (![a, b] : Fin 2 → ℤ) ≠ 0 := fun h0 => hb (by simpa using congrFun h0 1)
  rw [sum_delta_rat hx, gcdMod_degChange, Rat.logHeight₁_eq_log_max]
  have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcross : a * q.den = q.num * b := by
    have e := Rat.mul_den_eq_num q
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have e2 : (a : ℚ) * q.den = q.num * b := by
      rw [← e, hq]
      field_simp
    exact_mod_cast e2
  have hcop : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact q.reduced
  obtain ⟨t, ht⟩ : (q.den : ℤ) ∣ b := by
    have : (q.den : ℤ) ∣ q.num * b := ⟨a, by rw [← hcross]; ring⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have hat : a = q.num * t := by
    have : a * q.den = q.num * t * q.den := by rw [hcross, ht]; ring
    exact mul_right_cancel₀ hden this
  have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact hb ht
  have hgcd : Int.gcd (![a, b] 0) (![a, b] 1) = t.natAbs := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hat, ht, Int.gcd_mul_right, Int.isCoprime_iff_gcd_eq_one.1 hcop, one_mul]
  have hmax : max a.natAbs b.natAbs = max q.num.natAbs q.den * t.natAbs := by
    rw [hat, ht, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      max_mul_of_nonneg _ _ (Nat.zero_le _)]
  rw [hgcd, hmax, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (lt_max_of_lt_right (Nat.pos_of_ne_zero q.den_nz)).ne')
      (by exact_mod_cast (Int.natAbs_pos.2 ht0).ne')]
  ring

/-- **Alpöge's abc height of `a/b`** is the size of the representative minus Beal's finite heights. -/
theorem absoluteLogHeight_eq_sub_delta {a b : ℤ} (hb : b ≠ 0) :
    Alpoge.AbcInequalityFields.AbcStatement.absoluteLogHeight ((a : ℚ) / b) =
      Real.log (max a.natAbs b.natAbs : ℕ) -
        ∑ᶠ v : FinPlace ℚ, v.place.weight * Spectral.delta v (fun i => ((![a, b] i : ℤ) : ℚ)) := by
  rw [RH.AbcRow.absoluteLogHeight_rat, ← Rat.logHeight₁_eq_log_max, logHeight₁_eq_sub_delta hb]

/-- **The BSD row's naive height of a rational point** with `x = a/b` is the size of the representative minus Beal's
finite heights. -/
theorem naiveHeight_eq_sub_delta {A B : ℤ} {x y : ℚ}
    (hP : (Alpoge.Corollaries.shortWeierstrass A B).toAffine.Nonsingular x y) {a b : ℤ} (hb : b ≠ 0)
    (hx : x = a / b) :
    (WeierstrassCurve.Affine.Point.some x y hP).naiveHeight = Real.log (max a.natAbs b.natAbs : ℕ) -
      ∑ᶠ v : FinPlace ℚ, v.place.weight * Spectral.delta v (fun i => ((![a, b] i : ℤ) : ℚ)) := by
  rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁]
  simp only [WeierstrassCurve.Affine.Point.xRep, Matrix.cons_val_zero]
  rw [hx, logHeight₁_eq_sub_delta hb]

end Heights

end RH.SpectralShtuka
