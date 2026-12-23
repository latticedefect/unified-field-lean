import Vendor.Whole.Dec22.HartnollAdelic.WaveSymSq
import Vendor.Whole.Dec22.HartnollAdelic.RankinPole
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Eisenstein coefficients of any level and character have a double pole

For `b : ℕ → ℂ` with Hecke's recursion and `∑ |b(n)|² n^{−σ}` convergent for `σ > 1`:

* `HeckeRec.sq_coprime_hasProd`: the Euler product of `∑_{(n,N)=1} b(n)² n^{−σ}`, the factor at `p ∤ N` being
  `(1 + X)/((1 − X)(1 − (b(p)² − 2)X + X²))`, `X = p^{−σ}`.
* `HeckeRec.sq_coprime_eq_L`: if `b(p) = χ(p)p^{it} + χ⁻¹(p)p^{−it}` at every `p ∤ N`, that series is
  `L(1_N, σ)² L(χ², σ − 2it) L(χ⁻², σ + 2it)/L(1_N, 2σ)`.
* `HeckeRec.twist_double_pole`: then `(σ − 1)² ∑ |b(n)|² n^{−σ}` stays above a positive constant as `σ → 1⁺`: the pole of
  `L(1_N, ·)` at `1` is doubled, and `L(χ², 1 − 2it) L(χ⁻², 1 + 2it) ≠ 0` (Mathlib's non-vanishing on `Re s = 1`).

For every odd Hecke wave (`HeckeWave.no_twisted_eisenstein`): its Rankin–Selberg series has at most a simple pole at
`σ = 1` (`HeckeWave.rankin_pole_bound`), so for no Dirichlet character `χ` mod `N` and real `t` is
`λ_p/√p = χ(p)p^{it} + χ⁻¹(p)p^{−it}` at every `p ∤ N`.

On the proof path: these are the Hecke eigenvalues of the Eisenstein series `E_{χ, χ⁻¹}(z, ½ + it)` of level `N`, the
GL₁ data of ℚ. Hartnoll–Yang's eq. 117 asks for such a glue of the wave's local characters; none exists, of any level.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real Set Filter Topology

namespace HeckeRec

variable {b : ℕ → ℂ} (hb : HeckeRec b)
include hb

/-- **The Euler product of `∑_{(n,N)=1} b(n)² n^{−σ}`**, the factor at `p ∤ N` being
`(1 + X)/((1 − X)(1 − (b(p)² − 2)X + X²))`, `X = p^{−σ}`, and `1` at `p ∣ N`. -/
theorem sq_coprime_hasProd (hb0 : b 0 = 0) (N : ℕ) {σ : ℝ} (hσ : 1 < σ)
    (hsum : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime N then
        (1 + (p : ℂ) ^ (-(σ : ℂ))) * ((1 - (p : ℂ) ^ (-(σ : ℂ))) *
          (1 - (b p ^ 2 - 2) * (p : ℂ) ^ (-(σ : ℂ)) + ((p : ℂ) ^ (-(σ : ℂ))) ^ 2))⁻¹ else 1)
      (∑' n : ℕ, if n.Coprime N then b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ)) else 0) := by
  set f : ℕ → ℂ := fun n => if n.Coprime N then b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ)) else 0 with hf
  have hf1 : f 1 = 1 := by simp [hf, hb.one]
  have hf0 : f 0 = 0 := by simp [hf, hb0]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    simp only [hf, Nat.coprime_mul_iff_left]
    by_cases hm : m.Coprime N
    · by_cases hn : n.Coprime N
      · rw [if_pos ⟨hm, hn⟩, if_pos hm, if_pos hn, hb.mul m n h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring
      · rw [if_neg (fun h' => hn h'.2), if_neg hn, mul_zero]
    · rw [if_neg (fun h' => hm h'.1), if_neg hm, zero_mul]
  have hsumf : Summable (fun n => ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hsum
    simp only [hf]
    split_ifs
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp [hb0]
      · rw [norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos h0]
        simp
    · rw [norm_zero]
      positivity
  have he := EulerProduct.eulerProduct_hasProd hf1 hmul hsumf hf0
  have hfun : (fun p : Nat.Primes => ∑' e, f ((p : ℕ) ^ e)) = fun p : Nat.Primes => if (p : ℕ).Coprime N then
        (1 + (p : ℂ) ^ (-(σ : ℂ))) * ((1 - (p : ℂ) ^ (-(σ : ℂ))) *
          (1 - (b p ^ 2 - 2) * (p : ℂ) ^ (-(σ : ℂ)) + ((p : ℂ) ^ (-(σ : ℂ))) ^ 2))⁻¹ else 1 := by
    funext p
    have hpp := p.2
    by_cases hc : (p : ℕ).Coprime N
    · rw [if_pos hc]
      have hXn : ‖(p : ℂ) ^ (-(σ : ℂ))‖ < 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hpp.pos]
        simp only [neg_re, ofReal_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
      have hpt : ∀ e : ℕ, f ((p : ℕ) ^ e) = b ((p : ℕ) ^ e) ^ 2 * ((p : ℂ) ^ (-(σ : ℂ))) ^ e := fun e => by
        simp only [hf]
        rw [if_pos (Nat.Coprime.pow_left e hc)]
        congr 1
        rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
      have hloc_sum : Summable fun e : ℕ => b ((p : ℕ) ^ e) ^ 2 * ((p : ℂ) ^ (-(σ : ℂ))) ^ e := by
        have h1 : Summable fun e : ℕ => ‖f ((p : ℕ) ^ e)‖ :=
          hsumf.comp_injective (Nat.pow_right_injective hpp.two_le)
        exact h1.of_norm.congr hpt
      have hloc := hb.sq_local_hasSum_of_summable hpp hloc_sum hXn
      rw [tsum_congr hpt, hloc.tsum_eq]
    · rw [if_neg hc]
      rw [tsum_eq_single 0]
      · simpa using hf1
      · intro e he0
        simp only [hf]
        rw [if_neg]
        exact fun h' => hc (Nat.Coprime.coprime_dvd_left (dvd_pow_self (p : ℕ) he0) h')
  rw [← hfun]
  exact he

/-- **Eisenstein coefficients of level `N`**: if `b(p) = χ(p)p^{it} + χ⁻¹(p)p^{−it}` at every `p ∤ N`, then
`∑_{(n,N)=1} b(n)² n^{−σ} = L(1_N, σ)² L(χ², σ − 2it) L(χ⁻², σ + 2it)/L(1_N, 2σ)` for `σ > 1`. -/
theorem sq_coprime_eq_L (hb0 : b 0 = 0) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ)
    (htw : ∀ p : ℕ, p.Prime → p.Coprime N →
      b p = χ p * (p : ℂ) ^ ((t : ℂ) * I) + χ⁻¹ p * (p : ℂ) ^ (-((t : ℂ) * I)))
    {σ : ℝ} (hσ : 1 < σ) (hsum : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    ∑' n : ℕ, (if n.Coprime N then b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ)) else 0) =
      DirichletCharacter.LFunctionTrivChar N σ * DirichletCharacter.LFunctionTrivChar N σ *
        (χ ^ 2).LFunction (σ - 2 * t * I) * (χ⁻¹ ^ 2).LFunction (σ + 2 * t * I) /
          DirichletCharacter.LFunctionTrivChar N (2 * σ) := by
  have hre1 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hre2 : 1 < ((σ : ℂ) - 2 * t * I).re := by simpa using hσ
  have hre3 : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  have hre4 : 1 < ((2 : ℂ) * σ).re := by simp; linarith
  have hL : ∀ (ψ : DirichletCharacter ℂ N) (s : ℂ), 1 < s.re →
      HasProd (fun p : Nat.Primes => (1 - ψ p * (p : ℂ) ^ (-s))⁻¹) (ψ.LFunction s) := fun ψ s hs => by
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd ψ hs
  have hne : DirichletCharacter.LFunctionTrivChar N (2 * σ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)) hre4.le
  have hA := ((((hL 1 σ hre1).mul (hL 1 σ hre1)).mul (hL (χ ^ 2) _ hre2)).mul (hL (χ⁻¹ ^ 2) _ hre3)).div₀
    (hL 1 _ hre4) hne
  have hB := hb.sq_coprime_hasProd hb0 N hσ hsum
  refine hB.unique (hA.congr_fun fun p => ?_)
  have hpp := p.2
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  set X : ℂ := (p : ℂ) ^ (-(σ : ℂ)) with hX
  by_cases hc : (p : ℕ).Coprime N
  · rw [if_pos hc]
    have hu : IsUnit ((p : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime _ _).2 hc
    have h1 : (1 : DirichletCharacter ℂ N) p = 1 := MulChar.one_apply hu
    have hχχ : χ p * χ⁻¹ p = 1 := by
      have := congrArg (fun ψ : DirichletCharacter ℂ N => ψ p) (mul_inv_cancel χ)
      simp only [MulChar.coeToFun_mul, Pi.mul_apply, h1] at this
      exact this
    set e : ℂ := (p : ℂ) ^ ((t : ℂ) * I) with he
    set e' : ℂ := (p : ℂ) ^ (-((t : ℂ) * I)) with he'
    have hee : e * e' = 1 := by
      rw [he, he', ← Complex.cpow_add _ _ hp0, add_neg_cancel, Complex.cpow_zero]
    set u : ℂ := χ p * e with hu'
    set v : ℂ := χ⁻¹ p * e' with hv'
    have huv : u * v = 1 := by
      rw [hu', hv']
      linear_combination (χ p * χ⁻¹ p) * hee + hχχ
    have hbp : b p = u + v := htw p hpp hc
    have h2 : (χ ^ 2) p * (p : ℂ) ^ (-((σ : ℂ) - 2 * t * I)) = u ^ 2 * X := by
      rw [pow_two, MulChar.mul_apply, hu', hX, pow_two]
      have : (p : ℂ) ^ (-((σ : ℂ) - 2 * t * I)) = e * e * (p : ℂ) ^ (-(σ : ℂ)) := by
        rw [he, ← Complex.cpow_add _ _ hp0, ← Complex.cpow_add _ _ hp0]
        ring_nf
      rw [this]
      ring
    have h3 : (χ⁻¹ ^ 2) p * (p : ℂ) ^ (-((σ : ℂ) + 2 * t * I)) = v ^ 2 * X := by
      rw [pow_two, MulChar.mul_apply, hv', hX, pow_two]
      have : (p : ℂ) ^ (-((σ : ℂ) + 2 * t * I)) = e' * e' * (p : ℂ) ^ (-(σ : ℂ)) := by
        rw [he', ← Complex.cpow_add _ _ hp0, ← Complex.cpow_add _ _ hp0]
        ring_nf
      rw [this]
      ring
    have h4 : (1 : ℂ) * (p : ℂ) ^ (-((2 : ℂ) * σ)) = X ^ 2 := by
      rw [one_mul, hX, ← Complex.cpow_nat_mul]
      push_cast
      ring_nf
    have hX1 : (1 : ℂ) - X ≠ 0 := by
      intro h0
      have hXeq : X = 1 := by linear_combination -h0
      have hXn : ‖X‖ < 1 := by
        rw [hX, Complex.norm_natCast_cpow_of_pos hpp.pos]
        simp only [neg_re, ofReal_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
      rw [hXeq, norm_one] at hXn
      exact lt_irrefl _ hXn
    have hQ : 1 - (b p ^ 2 - 2) * X + X ^ 2 = (1 - u ^ 2 * X) * (1 - v ^ 2 * X) := by
      rw [hbp]
      linear_combination (-2 * X - X ^ 2 * (1 + u * v)) * huv
    rw [h1, one_mul, h2, h3, h4, hQ, div_eq_mul_inv, inv_inv]
    have hsq : (1 : ℂ) - X ^ 2 = (1 - X) * (1 + X) := by ring
    rw [hsq]
    field_simp
  · rw [if_neg hc]
    have hu : ¬ IsUnit ((p : ℕ) : ZMod N) := fun h => hc ((ZMod.isUnit_iff_coprime _ _).1 h)
    simp [MulChar.map_nonunit _ hu]

/-- **The double pole.** If `b(p) = χ(p)p^{it} + χ⁻¹(p)p^{−it}` at every `p ∤ N` and `∑ |b(n)|² n^{−σ}` converges for
`σ > 1`, then `(σ − 1)² ∑ |b(n)|² n^{−σ}` stays above a positive constant as `σ → 1⁺`. -/
theorem twist_double_pole (hb0 : b 0 = 0) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ)
    (htw : ∀ p : ℕ, p.Prime → p.Coprime N →
      b p = χ p * (p : ℂ) ^ ((t : ℂ) * I) + χ⁻¹ p * (p : ℂ) ^ (-((t : ℂ) * I)))
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), c ≤ (σ - 1) ^ 2 * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
  set Lt : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar N with hLt
  set r : ℂ := ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹) with hr
  have hr0 : 0 < ‖r‖ := by
    refine norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    intro h0
    have h1 : (p : ℂ)⁻¹ = 1 := by linear_combination -h0
    rw [inv_eq_one] at h1
    have := congrArg Complex.re h1
    simp at this
    exact (Nat.prime_of_mem_primeFactors hp).ne_one this
  -- real `σ → 1⁺` inside the complex punctured neighbourhood
  have hto : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact_mod_cast (ne_of_gt (show (1 : ℝ) < σ from hσ))
  have hres : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * Lt σ) (𝓝[>] (1 : ℝ)) (𝓝 r) :=
    DirichletCharacter.LFunctionTrivChar_residue_one.comp hmap
  have hres_ev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), ‖r‖ / 2 < ‖((σ : ℂ) - 1) * Lt σ‖ :=
    hres.norm.eventually (lt_mem_nhds (by linarith))
  -- `L(1_N, 2σ)` stays bounded
  have hcont2 : ContinuousAt Lt 2 :=
    (DirichletCharacter.differentiableAt_LFunction 1 2 (Or.inl (by norm_num))).continuousAt
  have h2σ : Tendsto (fun σ : ℝ => Lt (2 * σ)) (𝓝[>] (1 : ℝ)) (𝓝 (Lt 2)) := by
    have : Tendsto (fun σ : ℝ => (2 : ℂ) * σ) (𝓝[>] (1 : ℝ)) (𝓝 2) := by
      simpa using hto.const_mul (2 : ℂ)
    exact hcont2.tendsto.comp this
  have h2σ_ev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), ‖Lt (2 * σ)‖ < ‖Lt 2‖ + 1 :=
    h2σ.norm.eventually (gt_mem_nhds (by linarith))
  -- the two twisted `L`-values stay away from zero
  have hP : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      c₂ ≤ ‖(χ ^ 2).LFunction (σ - 2 * t * I) * (χ⁻¹ ^ 2).LFunction (σ + 2 * t * I)‖ := by
    by_cases hc : χ ^ 2 ≠ 1 ∨ t ≠ 0
    · have hinv : χ⁻¹ ^ 2 ≠ 1 ∨ t ≠ 0 := by
        rcases hc with h | h
        · left
          rw [inv_pow]
          exact fun h' => h (inv_eq_one.1 h')
        · exact Or.inr h
      have hs1 : χ ^ 2 ≠ 1 ∨ (1 - 2 * t * I : ℂ) ≠ 1 := by
        rcases hc with h | h
        · exact Or.inl h
        · right
          intro h'
          have := congrArg Complex.im h'
          simp at this
          exact h this
      have hs2 : χ⁻¹ ^ 2 ≠ 1 ∨ (1 + 2 * t * I : ℂ) ≠ 1 := by
        rcases hinv with h | h
        · exact Or.inl h
        · right
          intro h'
          have := congrArg Complex.im h'
          simp at this
          exact h this
      have hne1 := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2) hs1 (by simp)
      have hne2 := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ⁻¹ ^ 2) hs2 (by simp)
      have hc1 : ContinuousAt (χ ^ 2).LFunction (1 - 2 * t * I) :=
        (DirichletCharacter.differentiableAt_LFunction _ _ hs1.symm).continuousAt
      have hc2 : ContinuousAt (χ⁻¹ ^ 2).LFunction (1 + 2 * t * I) :=
        (DirichletCharacter.differentiableAt_LFunction _ _ hs2.symm).continuousAt
      have ht1 : Tendsto (fun σ : ℝ => (σ : ℂ) - 2 * t * I) (𝓝[>] (1 : ℝ)) (𝓝 (1 - 2 * t * I)) :=
        hto.sub_const _
      have ht2 : Tendsto (fun σ : ℝ => (σ : ℂ) + 2 * t * I) (𝓝[>] (1 : ℝ)) (𝓝 (1 + 2 * t * I)) :=
        hto.add_const _
      have hprod := ((hc1.tendsto.comp ht1).mul (hc2.tendsto.comp ht2)).norm
      have hpos : 0 < ‖(χ ^ 2).LFunction (1 - 2 * t * I) * (χ⁻¹ ^ 2).LFunction (1 + 2 * t * I)‖ :=
        norm_pos_iff.2 (mul_ne_zero hne1 hne2)
      refine ⟨_, half_pos hpos, ?_⟩
      filter_upwards [hprod.eventually (lt_mem_nhds (half_lt_self hpos))] with σ hσ
      exact hσ.le
    · push Not at hc
      obtain ⟨hχ, ht⟩ := hc
      have hχ' : χ⁻¹ ^ 2 = 1 := by rw [inv_pow, hχ, inv_one]
      refine ⟨(‖r‖ / 2) ^ 2, by positivity, ?_⟩
      have hlt2 : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), σ < 2 := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ using hσ.2
      filter_upwards [hres_ev, hlt2, self_mem_nhdsWithin] with σ hσ h2 h1
      have h1' : (1 : ℝ) < σ := h1
      rw [hχ, hχ', ht]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, add_zero]
      have hn : ‖((σ : ℂ) - 1)‖ = σ - 1 := by
        rw [show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      have hL : ‖r‖ / 2 < ‖Lt σ‖ := by
        rw [norm_mul, hn] at hσ
        have : (σ - 1) * ‖Lt σ‖ ≤ ‖Lt σ‖ := by
          have := norm_nonneg (Lt σ)
          nlinarith
        linarith
      rw [norm_mul, ← pow_two]
      show (‖r‖ / 2) ^ 2 ≤ ‖Lt σ‖ ^ 2
      exact pow_le_pow_left₀ (by positivity) hL.le 2
  obtain ⟨c₂, hc₂, hP⟩ := hP
  refine ⟨(‖r‖ / 2) ^ 2 * c₂ / (‖Lt 2‖ + 1), by positivity, ?_⟩
  filter_upwards [hres_ev, h2σ_ev, hP, self_mem_nhdsWithin] with σ hσr hσ2 hσP h1
  have h1' : (1 : ℝ) < σ := h1
  have hs := hsum σ h1'
  -- the full sum dominates the coprime one
  have hdom : ‖∑' n : ℕ, (if n.Coprime N then b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ)) else 0)‖ ≤
      ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
    have hle : ∀ n : ℕ, ‖(if n.Coprime N then b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ)) else 0)‖ ≤
        ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := fun n => by
      split_ifs
      · rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          simp [hb0]
        · rw [norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos h0]
          simp
      · rw [norm_zero]
        positivity
    have hsn : Summable fun n : ℕ => ‖(if n.Coprime N then b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ)) else 0)‖ :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hs
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)
  rw [hb.sq_coprime_eq_L hb0 χ t htw h1' hs] at hdom
  have hn : ‖((σ : ℂ) - 1)‖ = σ - 1 := by
    rw [show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  rw [norm_mul, hn] at hσr
  set P := ‖(χ ^ 2).LFunction (σ - 2 * t * I) * (χ⁻¹ ^ 2).LFunction (σ + 2 * t * I)‖ with hPdef
  have hnormA : ‖Lt σ * Lt σ * (χ ^ 2).LFunction (σ - 2 * t * I) * (χ⁻¹ ^ 2).LFunction (σ + 2 * t * I) /
      Lt (2 * σ)‖ = ‖Lt σ‖ ^ 2 * P / ‖Lt (2 * σ)‖ := by
    rw [norm_div, hPdef, norm_mul, norm_mul, norm_mul, norm_mul]
    ring
  rw [hnormA] at hdom
  have hD0 : 0 < ‖Lt (2 * σ)‖ := by
    refine norm_pos_iff.2 (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr ?_) ?_)
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · simp; linarith
  have hσ0 : 0 < σ - 1 := by linarith
  have key : (‖r‖ / 2) ^ 2 * c₂ / (‖Lt 2‖ + 1) ≤ (σ - 1) ^ 2 * (‖Lt σ‖ ^ 2 * P / ‖Lt (2 * σ)‖) := by
    have e : (σ - 1) ^ 2 * (‖Lt σ‖ ^ 2 * P / ‖Lt (2 * σ)‖) = ((σ - 1) * ‖Lt σ‖) ^ 2 * P / ‖Lt (2 * σ)‖ := by
      ring
    rw [e]
    have hA : (‖r‖ / 2) ^ 2 ≤ ((σ - 1) * ‖Lt σ‖) ^ 2 := pow_le_pow_left₀ (by positivity) hσr.le 2
    have hB : (‖r‖ / 2) ^ 2 * c₂ ≤ ((σ - 1) * ‖Lt σ‖) ^ 2 * P :=
      mul_le_mul hA hσP hc₂.le (by positivity)
    calc (‖r‖ / 2) ^ 2 * c₂ / (‖Lt 2‖ + 1) ≤ ((σ - 1) * ‖Lt σ‖) ^ 2 * P / (‖Lt 2‖ + 1) :=
          div_le_div_of_nonneg_right hB (by positivity)
      _ ≤ ((σ - 1) * ‖Lt σ‖) ^ 2 * P / ‖Lt (2 * σ)‖ :=
          div_le_div_of_nonneg_left (by positivity) hD0 hσ2.le
  calc (‖r‖ / 2) ^ 2 * c₂ / (‖Lt 2‖ + 1) ≤ (σ - 1) ^ 2 * (‖Lt σ‖ ^ 2 * P / ‖Lt (2 * σ)‖) := key
    _ ≤ (σ - 1) ^ 2 * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_left hdom (by positivity)

end HeckeRec

/-- **No Eisenstein series of any level and character carries an odd Hecke wave's eigenvalues**: for no Dirichlet
character `χ` mod `N` and real `t` is `λ_p/√p = χ(p)p^{it} + χ⁻¹(p)p^{−it}` at every `p ∤ N`. The wave's Rankin–Selberg
series has at most a simple pole at `σ = 1` (`HeckeWave.rankin_pole_bound`); such coefficients would give it a double one
(`HeckeRec.twist_double_pole`). -/
theorem HeckeWave.no_twisted_eisenstein {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) :
    ¬ ∀ p : ℕ, p.Prime → p.Coprime N →
      lam p / (√(p : ℝ) : ℂ) = χ p * (p : ℂ) ^ ((t : ℂ) * I) + χ⁻¹ p * (p : ℂ) ^ (-((t : ℂ) * I)) := by
  intro htw
  obtain ⟨C₁, b, -, hHR, hb0, -, hbp, hsum, M, hM⟩ := h.rankin_pole_bound
  have htw' : ∀ p : ℕ, p.Prime → p.Coprime N →
      b p = χ p * (p : ℂ) ^ ((t : ℂ) * I) + χ⁻¹ p * (p : ℂ) ^ (-((t : ℂ) * I)) :=
    fun p hp hc => (hbp p hp).trans (htw p hp hc)
  obtain ⟨c, hc, hev⟩ := hHR.twist_double_pole hb0 χ t htw' hsum
  set M' := max M 0 with hM'
  have h1 : Tendsto (fun σ : ℝ => (σ - 1) * M') (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun σ : ℝ => (σ - 1) * M') (𝓝 (1 : ℝ)) (𝓝 ((1 - 1) * M')) :=
      ((continuous_id.sub continuous_const).mul continuous_const).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), σ < 2 ∧ (σ - 1) * M' < c := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2), h1.eventually (gt_mem_nhds hc)] with σ hσ h2
    exact ⟨hσ.2, h2⟩
  obtain ⟨σ, hcσ, ⟨h2, hlt⟩, h1σ⟩ := (hev.and (hsmall.and self_mem_nhdsWithin)).exists
  have h1σ' : (1 : ℝ) < σ := h1σ
  have hS := hM σ ⟨h1σ', h2.le⟩
  have hpos : (0 : ℝ) ≤ σ - 1 := by linarith
  have key := mul_le_mul_of_nonneg_left (hS.trans (le_max_left M 0)) hpos
  have e : (σ - 1) ^ 2 * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) =
      (σ - 1) * ((σ - 1) * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) := by ring
  rw [e] at hcσ
  linarith

end RH.BilliardBound
