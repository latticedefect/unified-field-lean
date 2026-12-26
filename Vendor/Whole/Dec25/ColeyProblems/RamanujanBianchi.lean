import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Door
import Vendor.Whole.Dec24.GravityLaw.WaveBasis
import Vendor.Whole.Dec24.GravityLaw.Evolution
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls
import Vendor.Whole.Dec22.HartnollAdelic.RankinPole

/-!
# Ramanujan for the waves from the quantum Bianchi IX system: what unitarity and the walls give

DRAFT
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open RH.BilliardBound MeasureTheory Set Filter Topology
open UpperHalfPlane hiding I
open RH.HeckeTau (up down coe_up coe_down)
open scoped ENNReal MatrixGroups ComplexConjugate

/-! ## 1. `T_p` on the functions invariant under `W` -/

section Even

variable (p : ℕ) [Fact p.Prime]

/-- The reflection law for an even function: `z ↦ −z̄` keeps `T_p G` (the same reindexing `j ↦ −j` as `heckeOp_J`). -/
theorem heckeOp_J_even {G : ℍ → ℂ} (hT : Per G) (hJ : ∀ z, G (J • z) = G z) (τ : ℍ) :
    heckeOp p G (J • τ) = heckeOp p G τ := by
  have h1 : ∑ j ∈ Finset.range p, G (down p (j : ℤ) (J • τ)) = ∑ j ∈ Finset.range p, G (down p (j : ℤ) τ) := by
    have e : ∀ j : ℕ, G (down p (j : ℤ) (J • τ)) = G (gen 1 (pp p) (-1 * j) τ) := fun j => by
      rw [down_J, hJ, down_eq, neg_one_mul]
    rw [Finset.sum_congr rfl fun j _ => e j]
    have h := sum_gen_mul hT 1 (pp p) (m := -1) (isCoprime_one_left.neg_left) τ
    rw [coe_pp] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => by rw [down_eq]
  unfold heckeOp
  rw [up_J, hJ, h1]

/-- **`T_p` keeps the functions invariant under the reflection group `W` invariant.** -/
theorem heckeOp_even {G : ℍ → ℂ} (hG : ∀ (g : W) (z : ℍ), G (g • z) = G z) (g : W) (z : ℍ) :
    heckeOp p G (g • z) = heckeOp p G z := by
  have hSL : ∀ (γ : SL(2, ℤ)) (z : ℍ), G (γ • z) = G z := fun γ z => by
    obtain ⟨g, -, hg2⟩ := exists_W_SL γ
    rw [← hg2, hG]
  have hJ : ∀ z, G (J • z) = G z := fun z => by
    obtain ⟨g, -, hg2⟩ := exists_W_J
    rw [← hg2, hG]
  have hPer : Per G := fun n z => by rw [← modular_T_zpow_smul, hSL]
  have hSL' : ∀ (γ : SL(2, ℤ)) (z : ℍ), heckeOp p G (γ • z) = heckeOp p G z :=
    invariant_of_ST (heckeOp_S hSL) fun z => by rw [modular_T_smul]; exact heckeOp_add_one hPer z
  obtain ⟨s, h | h⟩ := W_cases g
  · rw [h.2, hSL']
  · rw [h.2, heckeOp_J_even p hPer hJ, hSL']

end Even

/-! ## 2. Equality in Cauchy–Schwarz -/

/-- `∑_j ∑_k (a_j − a_k)² = 2(n ∑ a_k² − (∑ a_k)²)`. -/
theorem sum_sum_sub_sq (s : Finset ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ s, ∑ k ∈ s, (a j - a k) ^ 2 = 2 * ((s.card : ℝ) * ∑ k ∈ s, a k ^ 2 - (∑ k ∈ s, a k) ^ 2) := by
  have e : ∀ j k, (a j - a k) ^ 2 = a j ^ 2 + a k ^ 2 - 2 * a j * a k := fun j k => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The same for complex numbers. -/
theorem sum_sum_norm_sub_sq (s : Finset ℕ) (v : ℕ → ℂ) :
    ∑ j ∈ s, ∑ k ∈ s, ‖v j - v k‖ ^ 2 = 2 * ((s.card : ℝ) * ∑ k ∈ s, ‖v k‖ ^ 2 - ‖∑ k ∈ s, v k‖ ^ 2) := by
  have e : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [e, Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib]
  rw [sum_sum_sub_sq s (fun k => (v k).re), sum_sum_sub_sq s (fun k => (v k).im)]
  ring

/-- **Equality in Cauchy–Schwarz**: if `‖∑_{k ∈ s} v_k‖² = |s| ∑ ‖v_k‖²`, all the `v_k` are equal. -/
theorem eq_of_sq_sum_eq (s : Finset ℕ) (v : ℕ → ℂ)
    (h : (s.card : ℝ) * ∑ k ∈ s, ‖v k‖ ^ 2 = ‖∑ k ∈ s, v k‖ ^ 2) : ∀ j ∈ s, ∀ k ∈ s, v j = v k := by
  have h0 : ∑ j ∈ s, ∑ k ∈ s, ‖v j - v k‖ ^ 2 = 0 := by rw [sum_sum_norm_sub_sq, h, sub_self, mul_zero]
  intro j hj k hk
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg ‖v j - v k‖).1 h0 j hj
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖v j - v k‖).1 h1 k hk
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h2
  exact h2

/-! ## 3. The equality case of `‖T_p F‖ ≤ (p + 1)‖F‖` -/

section Equality

variable (p : ℕ) [Fact p.Prime]

/-- **The vacuum's norm is attained only when every cover sees the same value.** If a continuous odd `F` of finite mass on
the tile has `T_p F = c F` with `‖c‖ = p + 1`, then at every point of `ℍ` the `p + 1` values `F(α_k z)` are equal. The chain of
`RH.BilliardBound.lintegral_hecke_sq_le` is then an equality, so its pointwise Cauchy–Schwarz is one on the tile; the defect is
invariant under `W` and continuous, so it vanishes everywhere. -/
theorem cosets_eq_of_norm_eq {F : ℍ → ℂ} (hFc : Continuous F) (hF : BilliardBound.Odd F) {c : ℂ}
    (hT : ∀ z, heckeOp p F z = c * F z) (hc : ‖c‖ = p + 1) (hfin : ∫⁻ z in tile, ‖F z‖ₑ ^ 2 ≠ ⊤) :
    ∀ z : ℍ, ∀ j ∈ Finset.range (p + 1), ∀ k ∈ Finset.range (p + 1), F (rgen p j z) = F (rgen p k z) := by
  set R := Finset.range (p + 1) with hRdef
  have hFm : Measurable F := hFc.measurable
  set N : ℝ≥0∞ := ((p + 1 : ℕ) : ℝ≥0∞) with hN
  have hNtop : N ≠ ⊤ := ENNReal.natCast_ne_top _
  -- pointwise Cauchy–Schwarz over the cosets
  have hpt : ∀ z, ‖heckeOp p F z‖ₑ ^ 2 ≤ N * ∑ k ∈ R, ‖F (rgen p k z)‖ₑ ^ 2 := by
    intro z
    rw [heckeOp_eq_sum]
    have h1 : ‖∑ k ∈ R, F (rgen p k z)‖ ^ 2 ≤ (R.card : ℝ) * ∑ k ∈ R, ‖F (rgen p k z)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq)
    rw [Finset.card_range] at h1
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)] at h2
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact h2
  have hmeasR : ∀ k ∈ R, Measurable fun z => ‖F (rgen p k z)‖ₑ ^ 2 := fun k hk =>
    (hFm.comp (continuous_rgen p hk).measurable).enorm.pow_const 2
  have hinv := lintegral_hecke_inv p (G := fun z => ‖F z‖ₑ ^ 2) (hFm.enorm.pow_const 2)
    (fun g z => by simp only [hF.enorm])
  have hRint : ∫⁻ z in tile, N * ∑ k ∈ R, ‖F (rgen p k z)‖ₑ ^ 2 = N ^ 2 * ∫⁻ z in tile, ‖F z‖ₑ ^ 2 := by
    rw [lintegral_const_mul' _ _ hNtop, lintegral_finsetSum' (f := fun k z => ‖F (rgen p k z)‖ₑ ^ 2) _
      fun k hk => (hmeasR k hk).aemeasurable, hinv, ← mul_assoc, sq]
  have hnorm : ‖c‖ₑ = N := by
    rw [← ofReal_norm, hc, hN, ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hLint : ∫⁻ z in tile, ‖heckeOp p F z‖ₑ ^ 2 = N ^ 2 * ∫⁻ z in tile, ‖F z‖ₑ ^ 2 := by
    simp_rw [hT, enorm_mul, mul_pow]
    rw [lintegral_const_mul _ ((hFm.enorm).pow_const 2), hnorm]
  have hLR : (fun z => ‖heckeOp p F z‖ₑ ^ 2) =ᵐ[volume.restrict tile]
      fun z => N * ∑ k ∈ R, ‖F (rgen p k z)‖ₑ ^ 2 := by
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hpt) ?_ ?_ ?_
    · rw [hLint]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hNtop) hfin
    · exact ((Finset.measurable_sum _ hmeasR).const_mul _).aemeasurable
    · rw [hLint, hRint]
  -- the defect, a real function
  set D : ℍ → ℝ := fun z => ((p : ℝ) + 1) * ∑ k ∈ R, ‖F (rgen p k z)‖ ^ 2 - ‖heckeOp p F z‖ ^ 2 with hD
  have hDae : D =ᵐ[volume.restrict tile] 0 := by
    filter_upwards [hLR] with z hz
    have e := congrArg ENNReal.toReal hz
    simp only [ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun k _ => ENNReal.pow_ne_top enorm_ne_top), hN, ENNReal.toReal_natCast] at e
    simp only [hD, Pi.zero_apply]
    rw [e]
    push_cast
    ring
  have hDc : Continuous D :=
    (continuous_const.mul (continuous_finset_sum _ fun k hk => (hFc.comp (continuous_rgen p hk)).norm.pow 2)).sub
      ((continuous_heckeOp p hFc).norm.pow 2)
  have hDtile : EqOn D 0 tile := Measure.eqOn_open_of_ae_eq hDae isOpen_tile hDc.continuousOn continuousOn_const
  -- the defect is invariant under `W`
  have hsumG : ∀ z, ∑ k ∈ R, ‖F (rgen p k z)‖ ^ 2 = (heckeOp p (fun w => ((‖F w‖ ^ 2 : ℝ) : ℂ)) z).re := fun z => by
    rw [heckeOp_eq_sum, Complex.re_sum]
    simp only [Complex.ofReal_re, hRdef]
  have hG : ∀ (g : W) (z : ℍ), (fun w => ((‖F w‖ ^ 2 : ℝ) : ℂ)) (g • z) = (fun w => ((‖F w‖ ^ 2 : ℝ) : ℂ)) z :=
    fun g z => by simp only [hF.norm]
  have hDW : ∀ (g : W) (z : ℍ), D (g • z) = D z := fun g z => by
    show ((p : ℝ) + 1) * ∑ k ∈ R, ‖F (rgen p k (g • z))‖ ^ 2 - ‖heckeOp p F (g • z)‖ ^ 2 =
      ((p : ℝ) + 1) * ∑ k ∈ R, ‖F (rgen p k z)‖ ^ 2 - ‖heckeOp p F z‖ ^ 2
    rw [hsumG, hsumG, heckeOp_even p hG g z, (heckeOp_odd (p := p) hF).norm g z]
  have hae : D =ᵐ[volume] 0 := by
    filter_upwards [isFundamentalDomain_tile.ae_covers] with z hz
    obtain ⟨g, hg⟩ := hz
    rw [Pi.zero_apply, ← hDW g z]
    exact hDtile hg
  have hD0 : D = 0 := (hDc.ae_eq_iff_eq (μ := (volume : Measure ℍ)) continuous_const).1 hae
  intro z j hj k hk
  have hz := congrFun hD0 z
  simp only [hD, Pi.zero_apply, sub_eq_zero] at hz
  rw [heckeOp_eq_sum] at hz
  refine eq_of_sq_sum_eq R (fun k => F (rgen p k z)) ?_ j hj k hk
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  exact hz

/-- **Equal values on the covers give every horizontal translation.** If at every point the `p + 1` values `F(α_k z)` are
equal, then `F(z + 1/p) = F(z)` and `F(p²z) = F(z)`, so every `1/p^{2k+1}` is a period; these are dense, and a continuous `F`
is constant along every horocycle `y = const`. -/
theorem translate_of_cosets_eq {F : ℍ → ℂ} (hFc : Continuous F)
    (hcos : ∀ z : ℍ, ∀ j ∈ Finset.range (p + 1), ∀ k ∈ Finset.range (p + 1), F (rgen p j z) = F (rgen p k z)) :
    ∀ (t : ℝ) (z : ℍ), F (t +ᵥ z) = F z := by
  have hpr : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpr.two_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  have h0p : (0 : ℕ) ≠ p := hpr.ne_zero.symm
  have h1p : (1 : ℕ) ≠ p := by omega
  have hup : ∀ z, F (up p z) = F (down p 0 z) := fun z => by
    have := hcos z p (Finset.self_mem_range_succ p) 0 (by simp)
    simpa [rgen, h0p] using this
  have hd1 : ∀ z, F (down p 1 z) = F (down p 0 z) := fun z => by
    have := hcos z 1 (by simp; omega) 0 (by simp)
    simpa [rgen, h1p, h0p] using this
  have e0 : ∀ w : ℍ, down p 0 (up p w) = w := fun w => by
    ext1
    rw [coe_down, coe_up]
    push_cast
    rw [add_zero]
    field_simp
  have e1 : ∀ w : ℍ, down p 1 (up p w) = ((1 / p : ℝ) +ᵥ w) := fun w => by
    ext1
    rw [coe_down, coe_up, coe_vadd]
    push_cast
    field_simp
    ring
  have e2 : ∀ (c : ℝ) (w : ℍ), up p (up p (c +ᵥ w)) = ((p : ℝ) ^ 2 * c) +ᵥ up p (up p w) := fun c w => by
    ext1
    simp only [coe_up, coe_vadd]
    push_cast
    ring
  have hper1 : ∀ w : ℍ, F ((1 / p : ℝ) +ᵥ w) = F w := fun w => by
    rw [← e1, hd1, e0]
  have hsq : ∀ w : ℍ, F (up p (up p w)) = F w := fun w => by
    rw [hup, e0]
  let S : AddSubgroup ℝ :=
    { carrier := {t | ∀ w : ℍ, F (t +ᵥ w) = F w}
      zero_mem' := fun w => by rw [zero_vadd]
      add_mem' := fun {a b} ha hb w => by rw [add_vadd, ha, hb]
      neg_mem' := fun {a} ha w => by rw [← ha (-a +ᵥ w), vadd_neg_vadd] }
  have hmem2 : ∀ t ∈ S, t / (p : ℝ) ^ 2 ∈ S := fun t ht w => by
    rw [← hsq ((t / (p : ℝ) ^ 2) +ᵥ w), e2, show (p : ℝ) ^ 2 * (t / (p : ℝ) ^ 2) = t by field_simp, ht, hsq]
  have hmemk : ∀ k : ℕ, (1 / p : ℝ) ^ (2 * k + 1) ∈ S := by
    intro k
    induction k with
    | zero =>
      rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
      exact hper1
    | succ k ih =>
      have e : (1 / p : ℝ) ^ (2 * (k + 1) + 1) = (1 / p : ℝ) ^ (2 * k + 1) / (p : ℝ) ^ 2 := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add, one_div_pow (p : ℝ) 2, mul_one_div]
      rw [e]
      exact hmem2 _ ih
  have hdense : Dense (S : Set ℝ) := by
    refine AddSubgroup.dense_of_not_isolated_zero S fun ε hε => ?_
    have hlt : (1 / p : ℝ) < 1 := by
      rw [div_lt_one hp0]
      exact_mod_cast hpr.one_lt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
    refine ⟨(1 / p : ℝ) ^ (2 * n + 1), hmemk n, by positivity, ?_⟩
    calc (1 / p : ℝ) ^ (2 * n + 1) ≤ (1 / p) ^ n := pow_le_pow_of_le_one (by positivity) hlt.le (by omega)
      _ < ε := hn
  intro t z
  have hcont : Continuous fun u : ℝ => F (u +ᵥ z) :=
    hFc.comp (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 (by
      simp only [Function.comp_def, coe_vadd]
      fun_prop))
  have hext := Continuous.ext_on hdense hcont continuous_const fun u hu => hu z
  exact congrFun hext t

/-- **A continuous odd function with equal values on the covers vanishes**: constant along the horocycles, and odd under
`z ↦ −z̄`, the reflection in the wall `Re z = 0`. -/
theorem eq_zero_of_cosets_eq {F : ℍ → ℂ} (hFc : Continuous F) (hF : BilliardBound.Odd F)
    (hcos : ∀ z : ℍ, ∀ j ∈ Finset.range (p + 1), ∀ k ∈ Finset.range (p + 1), F (rgen p j z) = F (rgen p k z)) :
    ∀ z, F z = 0 := by
  intro z
  have htr := translate_of_cosets_eq p hFc hcos
  obtain ⟨g, hg1, hg2⟩ := exists_W_J
  have hJ : F (J • z) = -F z := by rw [← hg2, hF, hg1]; simp
  have hJz : J • z = (-2 * z.re) +ᵥ z := by
    ext1
    rw [coe_J_smul, coe_vadd]
    apply Complex.ext <;> simp; ring
  rw [hJz, htr] at hJ
  linear_combination hJ / 2

end Equality

/-! ## 4. The bound is strict on every wave -/

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **Unitarity with the walls gives the strict trivial bound**: for every odd Hecke wave and every prime,
`‖λ_p‖ < p + 1`. The bound `p + 1` of `HeckeWave.lam_le` (the Hecke operator a sum of `p + 1` measure-preserving covers) is
attained only by a function constant along the horocycles, which the Dirichlet walls force to vanish. -/
theorem lam_lt (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) : ‖lam p‖ < p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine lt_of_le_of_ne (h.lam_le hp) fun heq => ?_
  have hcos := cosets_eq_of_norm_eq p h.continuous_upper h.oddW (h.heckeOp_eq p) heq h.lintegral_tile_ne_top
  have h0 := eq_zero_of_cosets_eq p h.continuous_upper h.oddW hcos
  obtain ⟨z₀, hz₀⟩ := RH.GravityLaw.WaveRamanujan.exists_ne h
  exact hz₀ (h0 z₀)

end RH.ColeyProblems
