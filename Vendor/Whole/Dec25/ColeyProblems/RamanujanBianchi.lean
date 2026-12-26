import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Door
import Vendor.Whole.Dec24.GravityLaw.WaveBasis
import Vendor.Whole.Dec24.GravityLaw.Evolution
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls
import Vendor.Whole.Dec22.HartnollAdelic.RankinPole

/-!
# Ramanujan for the waves from the quantum Bianchi IX system: what unitarity, the walls and Born positivity give

Target: `RH.GravityLaw.WaveRamanujan.RamanujanPetersson` (`(Re λ_p)² ≤ 4p` for every odd Hecke wave and prime). Not reached.
What is proved, with nothing assumed:

* **`lam_lt`: the first rung is strict.** For every odd Hecke wave and prime, `‖λ_p‖ < p + 1`. `T_p` is a sum of `p + 1`
  measure-preserving covers of the tile, so `‖T_p F‖ ≤ (p + 1)‖F‖` (`RH.BilliardBound.lintegral_hecke_sq_le`); if a wave
  attained it, Cauchy–Schwarz over the covers would be an equality on the tile (`cosets_eq_of_norm_eq`, through
  `lintegral_hecke_inv`), hence everywhere (the defect is `W`-invariant: `heckeOp_even`), so `ψ(pz) = ψ(z/p) = ψ((z+1)/p)`;
  then `1/p` and `p²` act trivially, every `1/p^{2k+1}` is a period, these are dense, and `ψ` is constant along the
  horocycles (`translate_of_cosets_eq`); the wall `Re z = 0` (oddness) makes it `0` (`eq_zero_of_cosets_eq`). The value
  `p + 1` is the vacuum's: `T_p 1 = (p + 1)·1` (`heckeOp_one`), and the constant is not a state of the walls
  (`const_not_odd`, `vacuum_excluded`).
  Corollaries: `satake_lt_wave` (`|α_p|, |β_p| < √p`, exponent `θ_p < ½` at each prime), `norm_Hop_lt`
  (`‖T_p f‖ < (p + 1)‖f‖` for every nonzero `f` in `L²` of the tile, through the wave basis of `WaveBasis`; not a uniform gap),
  `BianchiNine.HopK_U` (`T_p` maps the span of the waves to itself and commutes with the unitary Wheeler–DeWitt propagator),
  `BianchiNine.bianchiNine_strict_rung_one` (all of it with `quantum_walls` and `wheelerDeWitt_evolution` in one statement).
* **Unitarity at every rung is the first rung** (`vacuum_every_rung_iff`): the norm bound of every `T_{p^k}` (its number of
  covers, the vacuum's tower `1 + p + ⋯ + p^k`) holds for all `k` exactly when `|λ| ≤ p + 1`; `λ = q + ½` (`q ≥ 3`) satisfies it
  at every rung and has `λ² > 4q` (`vacuum_every_rung_not_ramanujan`). So no bound of Hecke operators by their covers, at any
  set of rungs, gives Ramanujan.
* **Born positivity at every rung is Ramanujan.** `SymPowBorn k`: the `k`-th symmetric power's Hecke eigenvalues have a
  Rankin–Selberg series converging on `σ > 1`. `symPowBorn_one`: true for every wave (the Born density `|ψ|²` against the
  Eisenstein series, `HeckeWave.rankin_pole_bound`). `symTrivial_of_symPowBorn`: `SymPowBorn k → SymTrivial k` (the local
  series `∑_e |h_e|² p^{−eσ}` has radius `|α|^{−2k}`, through the extreme monomials `symPowCoef_ge` and the sign
  `symPowCoef_smul`). `rp_of_symPowBorn : (∀ k, SymPowBorn k) → RamanujanPetersson`. `ramanujanExponent_of_symPowBorn`: rung
  `k` gives `θ = 1/(2k)`; `ramanujanExponent_quarter`: `SymPowBorn 2` gives `¼`.
* The exponent: `RamanujanExponent θ`; `ramanujanExponent_half` proved; `rp_iff_exponent_zero`. The input that stops `3/10`
  is stated as `TwistedRankinSelberg` (Luo–Rudnick–Sarnak's twisted Rankin–Selberg functions), not proved and not used.

**Triviality check.** `lam_lt` is not true by construction: the bound `p + 1` is attained by the constant (`heckeOp_one`),
and the proof uses oddness only at the last step, where it kills the constant. `norm_Hop_lt` is strict for each `f`, with no
uniform constant. `HopK_U` holds because `T_p` and `U(τ)` are diagonal on the same waves; it says no more than that. The bundle
`bianchiNine_strict_rung_one` carries `quantum_walls` along as a conjunct and adds no logic beyond its parts.
`vacuum_every_rung_iff` is `abs_heckePow_le_vacuum` with its `k = 1` case; the counterexample is a number. `SymPowBorn k` is
a hypothesis: at one prime its consequence is exactly the rung (`symTrivial_of_born`, and conversely the trivial bound makes the
local series converge), and its content for `k ≥ 2` is the existence of the `GL(k + 1)` state, the symmetric-power lift of the
`T^{k+1}` universe; `rp_of_symPowBorn` is then Langlands' argument (`rp_iff_symTrivial`). `symTrivial_one_born` reproves a known
rung by another route and gives nothing new. `rp_iff_exponent_zero` is a restatement.

**Not put in.** No uniform exponent `θ < ½`: every argument from one nonnegative series (`rankin_average`, `rankin_pole`,
Landau's lemma) or from `SymSqEntire` controls one local factor, which the rest of the Euler product can absorb. No proof of
`TwistedRankinSelberg → RamanujanExponent (3/10)`. No `GL(k + 1)` automorphic forms, so no lift: full unitarity of the local
`GL(k + 1, ℚ_p)` representation of a generic state (Tadić) would also give rung `k`, and cannot be stated in the tree's
language. No uniform spectral gap for `T_p` on `L²` of the tile.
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
    (continuous_const.mul (continuous_finsetSum _ fun k hk => (hFc.comp (continuous_rgen p hk)).norm.pow 2)).sub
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

/-! ## 5. Corollaries: the Satake parameters, every state, the vacuum -/

/-- **The strict first rung for a real eigenvalue**: if `|λ| < p + 1`, the Satake parameters of `λ/√p` are strictly below
`√p`. The strict form of `RH.BilliardBound.symTrivial_one`. -/
theorem satake_lt (p : ℕ) [Fact p.Prime] {lam : ℝ} {α β : ℂ}
    (hs : α + β = ((lam / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) (h : |lam| < p + 1) :
    ‖α‖ < √(p : ℝ) ∧ ‖β‖ < √(p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hs1 : 1 < √(p : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rcases satake_cases hs hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    exact ⟨hs1, hs1⟩
  · set x := α.re with hxdef
    set y := β.re with hydef
    set P : ℝ := (p : ℝ) with hP
    have hP1 : (1 : ℝ) < P := by rw [hP]; exact_mod_cast (Fact.out : p.Prime).one_lt
    have hs' : x + y = lam / √P := by simpa using congrArg Complex.re hs
    have hm' : x * y = 1 := by
      have := congrArg Complex.re hm
      simpa [Complex.mul_re, ha, hb] using this
    have hsum : (x + y) ^ 2 * P < (P + 1) ^ 2 := by
      rw [hs', div_pow, hss, div_mul_cancel₀ _ hp0.ne']
      exact sq_lt_sq' (neg_lt_of_abs_lt h) (lt_of_abs_lt h)
    have hD : (x ^ 2 + y ^ 2) * P - (P ^ 2 + 1) < 0 := by
      have e : (x + y) ^ 2 * P = (x ^ 2 + y ^ 2) * P + 2 * (x * y) * P := by ring
      rw [e, hm'] at hsum
      nlinarith
    have key : ∀ u v : ℝ, u * v = 1 → (u ^ 2 + v ^ 2) * P - (P ^ 2 + 1) < 0 → u ^ 2 < P := by
      intro u v huv hDu
      by_contra hc
      rw [not_lt] at hc
      have hu2 : u ^ 2 * v ^ 2 = 1 := by rw [← mul_pow, huv, one_pow]
      have e : (P * u ^ 2 - 1) * (u ^ 2 - P) =
          u ^ 2 * ((u ^ 2 + v ^ 2) * P - (P ^ 2 + 1)) + P * (1 - u ^ 2 * v ^ 2) := by ring
      rw [hu2, sub_self, mul_zero, add_zero] at e
      have h1 : 0 ≤ (P * u ^ 2 - 1) * (u ^ 2 - P) := mul_nonneg (by nlinarith) (by linarith)
      have h2 : u ^ 2 * ((u ^ 2 + v ^ 2) * P - (P ^ 2 + 1)) < 0 := mul_neg_of_pos_of_neg (by linarith) hDu
      linarith
    have hx2 : x ^ 2 < P := key x y hm' hD
    have hy2 : y ^ 2 < P := key y x (by rw [mul_comm]; exact hm') (by linarith)
    have ea : α = (x : ℂ) := Complex.ext rfl (by simp [ha])
    have eb : β = (y : ℂ) := Complex.ext rfl (by simp [hb])
    constructor
    · rw [ea, Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hx2
    · rw [eb, Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hy2

/-- **The strict first rung on every wave**: at every prime the Satake parameters of every odd Hecke wave are strictly below
`√p`, `|α_p|, |β_p| < p^{1/2}`: the exponent `θ_p < ½` at each prime. -/
theorem satake_lt_wave (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] {α β : ℂ}
    (hs : α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) :
    ‖α‖ < √(p : ℝ) ∧ ‖β‖ < √(p : ℝ) :=
  satake_lt p hs hm ((Complex.abs_re_le_norm _).trans_lt (lam_lt h Fact.out))

/-- **No state of the table reaches the vacuum's value**: for every nonzero `f` in `L²` of the tile, `‖T_p f‖ < (p + 1)‖f‖`.
The waves are a Hilbert basis of `L²` of the tile (`RH.GravityLaw.WaveBasis.exists_waveBasis`), `T_p` is diagonal on it with
eigenvalues `λ_j(p)`, each of modulus `< p + 1` (`lam_lt`); not a uniform gap. -/
theorem norm_Hop_lt (p : ℕ) [Fact p.Prime] {f : H} (hf : f ≠ 0) : ‖Hop p f‖ < (p + 1) * ‖f‖ := by
  obtain ⟨b, ψ, s, lam, hb, -, -, hH, -⟩ := RH.GravityLaw.WaveBasis.exists_waveBasis
  have hrep : ∀ j, b.repr (Hop p f) j = lam j p * b.repr f j := fun j => by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← Hop_symm, hH p j, inner_smul_left,
      Complex.conj_eq_iff_im.2 ((hb j).wave.lam_real Fact.out)]
  have hlt : ∀ j, ‖lam j p‖ < p + 1 := fun j => lam_lt (hb j).wave Fact.out
  have hc : ∃ j, b.repr f j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf
    refine (LinearIsometryEquiv.map_eq_zero_iff b.repr).1 (lp.ext ?_)
    funext j
    simp [hcon j]
  have hs1 : Summable fun j => ‖b.repr f j‖ ^ 2 := RH.GravityLaw.Evolution.memL2_iff.1 (lp.memℓp (b.repr f))
  have hle : ∀ k, ‖lam k p‖ ^ 2 * ‖b.repr f k‖ ^ 2 ≤ ((p : ℝ) + 1) ^ 2 * ‖b.repr f k‖ ^ 2 := fun k =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hlt k).le 2) (sq_nonneg _)
  have hsq : ‖Hop p f‖ ^ 2 < (((p : ℝ) + 1) * ‖f‖) ^ 2 := by
    rw [← b.repr.norm_map (Hop p f), ← b.repr.norm_map f, mul_pow, RH.GravityLaw.Evolution.normSq_L2,
      RH.GravityLaw.Evolution.normSq_L2, ← tsum_mul_left]
    simp_rw [hrep, norm_mul, mul_pow]
    obtain ⟨j, hj⟩ := hc
    refine Summable.tsum_lt_tsum (i := j) hle ?_ ?_ (hs1.mul_left _)
    · exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hlt j) (norm_nonneg _) two_ne_zero) (by positivity)
    · exact Summable.of_nonneg_of_le (fun k => by positivity) hle (hs1.mul_left _)
  have h0 : 0 ≤ ((p : ℝ) + 1) * ‖f‖ := by positivity
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 hsq

/-- **The vacuum saturates the bound**: the constant state has `T_p 1 = (p + 1) · 1`. -/
theorem heckeOp_one (p : ℕ) [Fact p.Prime] (z : ℍ) : heckeOp p (fun _ => (1 : ℂ)) z = p + 1 := by
  simp [heckeOp]
  ring

/-- **The walls exclude the vacuum**: the constant state is not odd under the reflection group of the table (it does not
vanish on the walls `Re z = 0`, `Re z = ½`, `|z| = 1`). -/
theorem const_not_odd : ¬ BilliardBound.Odd fun _ : ℍ => (1 : ℂ) := by
  intro h
  obtain ⟨g, hg1, -⟩ := exists_W_J
  have := h g UpperHalfPlane.I
  rw [hg1] at this
  norm_num at this

/-- **The vacuum's value is reached only by the vacuum**: a continuous odd function of finite mass on the tile with
`T_p F = c F` and `‖c‖ = p + 1` is zero. -/
theorem vacuum_excluded (p : ℕ) [Fact p.Prime] {F : ℍ → ℂ} (hFc : Continuous F) (hF : BilliardBound.Odd F) {c : ℂ}
    (hT : ∀ z, heckeOp p F z = c * F z) (hc : ‖c‖ = p + 1) (hfin : ∫⁻ z in tile, ‖F z‖ₑ ^ 2 ≠ ⊤) : F = 0 :=
  funext (eq_zero_of_cosets_eq p hFc hF (cosets_eq_of_norm_eq p hFc hF hT hc hfin))

/-! ## 6. In the terms of the quantum Bianchi IX system -/

namespace BianchiNine

open RH.GravityLaw.Evolution

/-- On the closed span of the waves of a Wheeler–DeWitt family, `T_p` acts on the `j`-th wave by `λ_j(p)`. -/
theorem Hop_vec (F : WaveFamily) (p : ℕ) [Fact p.Prime] (j : ℕ) : Hop p (F.vec j) = F.lam j p • F.vec j := by
  have h := F.wave j
  have hv : (F.vec j : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] fun z => F.ψ j z := F.vec_ae j
  have hEv : E (F.vec j) =ᵐ[volume] fun z : ℍ => F.ψ j z := E_ae h.oddW hv
  refine Lp.ext ?_
  filter_upwards [Hop_ae p (F.vec j), ae_restrict_of_ae (heckeOp_ae p hEv), Lp.coeFn_smul (F.lam j p) (F.vec j), hv]
    with z a b c d
  rw [a, b, h.heckeOp_eq p z, c, Pi.smul_apply, d, smul_eq_mul]

/-- `T_p` maps the closed span `K` of the waves into itself. -/
theorem Hop_mem (F : WaveFamily) (p : ℕ) [Fact p.Prime] {f : H} (hf : f ∈ F.space) : Hop p f ∈ F.space := by
  have hspan : Submodule.span ℂ (Set.range F.vec) ≤ (Submodule.span ℂ (Set.range F.vec)).comap (Hop p : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show Hop p (F.vec j) ∈ Submodule.span ℂ (Set.range F.vec)
    rw [Hop_vec F p j]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hf' : f ∈ closure (Submodule.span ℂ (Set.range F.vec) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hf
  show Hop p f ∈ ((Submodule.span ℂ (Set.range F.vec)).topologicalClosure : Set H)
  rw [Submodule.topologicalClosure_coe]
  exact map_mem_closure (Hop p).continuous hf' fun g hg => hspan hg

/-- `T_p` on `K`. -/
def HopK (F : WaveFamily) (p : ℕ) [Fact p.Prime] : F.space →L[ℂ] F.space :=
  ((Hop p).comp F.space.subtypeL).codRestrict F.space fun f => Hop_mem F p f.2

theorem HopK_unitVec (F : WaveFamily) (p : ℕ) [Fact p.Prime] (j : ℕ) :
    HopK F p (F.unitVec j) = F.lam j p • F.unitVec j := by
  apply Subtype.ext
  show Hop p ((‖F.vec j‖ : ℂ)⁻¹ • F.vec j) = F.lam j p • ((‖F.vec j‖ : ℂ)⁻¹ • F.vec j)
  rw [map_smul, Hop_vec F p j, smul_comm]

/-- **The Hecke operators are symmetries of the quantum Bianchi IX evolution**: on the closed span of the waves, `T_p`
commutes with the unitary Wheeler–DeWitt propagator `U(τ)` at every time. -/
theorem HopK_U (F : WaveFamily) (p : ℕ) [Fact p.Prime] (τ : ℝ) (f : F.space) :
    HopK F p (F.U τ f) = F.U τ (HopK F p f) := by
  have hdense : Dense (Submodule.span ℂ (Set.range F.basis) : Set F.space) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 F.basis.dense_span
  have hU : ∀ g : F.space, F.U τ g = (F.U τ).toContinuousLinearEquiv.toContinuousLinearMap g := fun g => rfl
  have key : (HopK F p).comp (F.U τ).toContinuousLinearEquiv.toContinuousLinearMap =
      (F.U τ).toContinuousLinearEquiv.toContinuousLinearMap.comp (HopK F p) := by
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨j, rfl⟩
    have hb : F.basis j = F.unitVec j := by simp [WaveFamily.basis]
    have hUj : F.U τ (F.basis j) = phase F.γ τ j • F.basis j := flow_basis F.basis F.γ τ j
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ← hU, hUj, map_smul]
    rw [hb, HopK_unitVec, map_smul, ← hb, hUj, smul_comm]
  exact congrArg (fun T : F.space →L[ℂ] F.space => T f) key

/-- **Quantum Bianchi IX gives the first rung of Langlands' tower, strictly.** In one statement:
* the walls, derived: Einstein's constraint for the vacuum Bianchi IX universe, quantised, is the Laplacian on the modular
  tile with zero on the walls (`RH.GravityLaw.QuantumWalls.quantum_walls`);
* a unitary Wheeler–DeWitt evolution `U(τ)` on the closed span `K` of the odd Hecke waves, with the Born measure a probability
  (`RH.GravityLaw.Evolution.wheelerDeWitt_evolution`), whose stationary states are the waves;
* the Hecke operators `T_p` (each a sum of `p + 1` measure-preserving covers of the tile) map `K` to itself and commute with
  `U(τ)`;
* every stationary state has `‖λ_p‖ < p + 1`, and every nonzero state `f` of `L²` of the tile has `‖T_p f‖ < (p + 1)‖f‖`;
* the value `p + 1` belongs to the vacuum, `T_p 1 = (p + 1) · 1`, which is not a state of the walls. -/
theorem bianchiNine_strict_rung_one {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    type_of% (RH.GravityLaw.QuantumWalls.quantum_walls hc hη) ∧
    (∃ F : WaveFamily,
      (∀ (τ : ℝ) (f g : F.space), inner ℂ (F.U τ f) (F.U τ g) = inner ℂ f g) ∧
      (∀ (τ : ℝ) (j : ℕ), F.U τ (F.vecK j) = Complex.exp (-Complex.I * F.γ j * τ) • F.vecK j) ∧
      (∀ f : F.space, ‖f‖ = 1 → ∀ τ : ℝ, IsProbabilityMeasure (born (F.U τ f : H))) ∧
      (∀ (p : ℕ) [Fact p.Prime] (j : ℕ), Hop p (F.vec j) = F.lam j p • F.vec j) ∧
      (∀ (p : ℕ) [Fact p.Prime] (τ : ℝ) (f : F.space), HopK F p (F.U τ f) = F.U τ (HopK F p f)) ∧
      ∀ (p : ℕ), p.Prime → ∀ j, ‖F.lam j p‖ < p + 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f : H), f ≠ 0 → ‖Hop p f‖ < (p + 1) * ‖f‖) ∧
    (∀ (p : ℕ) [Fact p.Prime] (z : ℍ), heckeOp p (fun _ => (1 : ℂ)) z = p + 1) ∧
    ¬ BilliardBound.Odd (fun _ : ℍ => (1 : ℂ)) := by
  obtain ⟨F⟩ := nonempty_waveFamily
  refine ⟨RH.GravityLaw.QuantumWalls.quantum_walls hc hη,
    ⟨F, fun τ f g => (F.U τ).inner_map_map f g, F.U_wave, fun f hf τ => F.born_probability hf τ,
      fun p _ j => Hop_vec F p j, fun p _ τ f => HopK_U F p τ f, fun p hp j => lam_lt (F.wave j) hp⟩,
    fun p _ f hf => norm_Hop_lt p hf, fun p _ z => heckeOp_one p z, const_not_odd⟩

end BianchiNine

/-! ## 7. Unitarity at every rung is the trivial bound at every rung -/

/-- **The vacuum bound at every rung is the first rung**: for `q ≥ 1`, the Hecke tower `a_k = heckePow q λ k` obeys the
vacuum's bound `|a_k| ≤ 1 + q + ⋯ + q^k` at every `k` (the norm bound of every Hecke operator `T_{q^k}`, a sum of
`1 + q + ⋯ + q^k` covers) exactly when `|λ| ≤ q + 1`. -/
theorem vacuum_every_rung_iff {q lam : ℝ} (hq : 1 ≤ q) :
    (∀ k : ℕ, |RH.BoostRotation.heckePow q lam k| ≤ ∑ j ∈ Finset.range (k + 1), q ^ j) ↔ |lam| ≤ q + 1 := by
  constructor
  · intro h
    have h1 := h 1
    simp only [RH.BoostRotation.heckePow, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      zero_add] at h1
    linarith
  · exact fun h k => abs_heckePow_le_vacuum hq h k

/-- **Unitarity at every rung does not give Ramanujan**: for every `q ≥ 3`, `λ = q + ½` obeys the vacuum's bound at every
rung and has `|λ| < q + 1`, and `λ² > 4q`. So no statement that only bounds each Hecke operator by its number of covers,
at every rung, implies `RamanujanPetersson`. -/
theorem vacuum_every_rung_not_ramanujan {q : ℝ} (hq : 3 ≤ q) :
    (∀ k : ℕ, |RH.BoostRotation.heckePow q (q + 1 / 2) k| ≤ ∑ j ∈ Finset.range (k + 1), q ^ j) ∧
      |q + 1 / 2| < q + 1 ∧ ¬ (q + 1 / 2) ^ 2 ≤ 4 * q := by
  have habs : |q + 1 / 2| = q + 1 / 2 := abs_of_pos (by linarith)
  refine ⟨(vacuum_every_rung_iff (by linarith)).2 (by rw [habs]; linarith), by rw [habs]; linarith, ?_⟩
  intro h
  nlinarith

/-! ## 8. Born positivity at every rung -/

/-- The coefficient of `X^e` in `∏_{i ≤ k} (1 − α^{k−i}β^i X)⁻¹`: the complete symmetric polynomial `h_e` in the Satake
parameters `α^{k−i}β^i` of the `k`-th symmetric power, its normalised Hecke eigenvalue at `p^e`. -/
def symPowCoef {R : Type*} [CommSemiring R] (α β : R) (k e : ℕ) : R :=
  ∑ t ∈ Finset.Nat.antidiagonalTuple (k + 1) e, ∏ i : Fin (k + 1), (α ^ (k - (i : ℕ)) * β ^ (i : ℕ)) ^ t i

theorem map_symPowCoef {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (α β : R) (k e : ℕ) :
    f (symPowCoef α β k e) = symPowCoef (f α) (f β) k e := by
  simp [symPowCoef, map_sum, map_prod, map_pow, map_mul]

/-- `h_e` is homogeneous of degree `ke` in `(α, β)`. -/
theorem symPowCoef_smul {R : Type*} [CommSemiring R] (c α β : R) (k e : ℕ) :
    symPowCoef (c * α) (c * β) k e = c ^ (k * e) * symPowCoef α β k e := by
  unfold symPowCoef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hsum : ∑ i, t i = e := Finset.Nat.mem_antidiagonalTuple.1 ht
  have hterm : ∀ i : Fin (k + 1), ((c * α) ^ (k - (i : ℕ)) * (c * β) ^ (i : ℕ)) ^ t i =
      (c ^ k) ^ t i * (α ^ (k - (i : ℕ)) * β ^ (i : ℕ)) ^ t i := fun i => by
    have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.1 i.2
    rw [← mul_pow, mul_pow c α, mul_pow c β]
    congr 1
    rw [show c ^ k = c ^ (k - (i : ℕ)) * c ^ (i : ℕ) by rw [← pow_add, Nat.sub_add_cancel hi]]
    ring
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul]

/-- For `a, b ≥ 0`, `h_e ≥ a^{ke}` and `h_e ≥ b^{ke}`: the two extreme monomials. -/
theorem symPowCoef_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k e : ℕ) :
    a ^ (k * e) ≤ symPowCoef a b k e ∧ b ^ (k * e) ≤ symPowCoef a b k e := by
  unfold symPowCoef
  have hnn : ∀ t ∈ Finset.Nat.antidiagonalTuple (k + 1) e,
      0 ≤ ∏ i : Fin (k + 1), (a ^ (k - (i : ℕ)) * b ^ (i : ℕ)) ^ t i := fun t _ => by positivity
  have hmem : ∀ i : Fin (k + 1), Pi.single i e ∈ Finset.Nat.antidiagonalTuple (k + 1) e := fun i => by
    rw [Finset.Nat.mem_antidiagonalTuple, Finset.sum_pi_single']
    simp
  have hval : ∀ i : Fin (k + 1), ∏ j : Fin (k + 1), (a ^ (k - (j : ℕ)) * b ^ (j : ℕ)) ^ (Pi.single i e : Fin (k + 1) → ℕ) j =
      (a ^ (k - (i : ℕ)) * b ^ (i : ℕ)) ^ e := fun i => by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => by simp [hj]]
    simp
  constructor
  · have h := Finset.single_le_sum hnn (hmem 0)
    rw [hval] at h
    simpa [pow_mul] using h
  · have h := Finset.single_le_sum hnn (hmem (Fin.last k))
    rw [hval] at h
    simpa [pow_mul] using h

/-- `h_e` of the first symmetric power is the wave's own tower: `symPowCoef α β 1 e = symTrace α β e`. -/
theorem symPowCoef_one (α β : ℂ) (e : ℕ) : symPowCoef α β 1 e = symTrace α β e := by
  unfold symPowCoef symTrace
  rw [Finset.Nat.antidiagonalTuple_two, Finset.sum_map]
  have hterm : ∀ x : ℕ × ℕ, ∏ i : Fin 2, (α ^ (1 - (i : ℕ)) * β ^ (i : ℕ)) ^
      (piFinTwoEquiv fun _ => ℕ).symm.toEmbedding x i = α ^ x.1 * β ^ x.2 := fun x => by
    simp [Fin.prod_univ_two, piFinTwoEquiv_symm_apply]
  rw [Finset.sum_congr rfl fun x _ => hterm x,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun x : ℕ × ℕ => α ^ x.1 * β ^ x.2)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => α ^ j * β ^ i) e

/-- Along a prime's powers a Hecke recursion is the tower of the Satake parameters: `b(p^e) = symTrace α β e`. -/
theorem heckeRec_pow_eq_symTrace {b : ℕ → ℂ} (hb : HeckeRec b) {p : ℕ} (hp : p.Prime) {α β : ℂ}
    (hs : α + β = b p) (hm : α * β = 1) (e : ℕ) : b (p ^ e) = symTrace α β e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    match e, ih with
    | 0, _ => simp [hb.one, symTrace]
    | 1, _ =>
      rw [pow_one, ← hs]
      simp [symTrace, Finset.sum_range_succ]
    | e + 2, ih =>
      rw [hb.pow_two_step hp e, symTrace_succ_succ, hm, one_mul, ih (e + 1) (by omega), ih e (by omega), hs]

/-- If `∑_e ((M² p^{−σ}))^e` converges for every `σ > 1`, then `M ≤ √p`. -/
theorem le_sqrt_of_geometric {p : ℝ} (hp : 1 < p) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ σ : ℝ, 1 < σ → Summable fun e : ℕ => (M ^ 2 * p ^ (-σ)) ^ e) : M ≤ √p := by
  have hp0 : 0 < p := by linarith
  have hlt : ∀ σ : ℝ, 1 < σ → M ^ 2 < p ^ σ := fun σ hσ => by
    have h1 := summable_geometric_iff_norm_lt_one.1 (h σ hσ)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hp0.le, ← div_eq_mul_inv,
      div_lt_one (Real.rpow_pos_of_pos hp0 σ)] at h1
    exact h1
  rw [Real.le_sqrt hM hp0.le]
  by_contra hc
  rw [not_le] at hc
  have hM2 : 0 < M ^ 2 := lt_trans hp0 hc
  set L := Real.logb p (M ^ 2) with hL
  have hL1 : 1 < L := by
    rw [hL, ← Real.logb_self_eq_one hp]
    exact Real.logb_lt_logb (by linarith) hp0 hc |>.trans_le' le_rfl
  have hσ := hlt ((1 + L) / 2) (by linarith)
  have hpow : p ^ ((1 + L) / 2) < p ^ L := Real.rpow_lt_rpow_of_exponent_lt hp (by linarith)
  rw [hL, Real.rpow_logb hp0 hp.ne' hM2] at hpow
  linarith

/-- **Born positivity at one prime gives the trivial bound on the `k`-th symmetric power**: if the local Rankin–Selberg series
`∑_e |h_e|² p^{−eσ}` of the `k`-th symmetric power converges for every `σ > 1`, every parameter `α^{k−j}β^j` is at most
`√p`. -/
theorem symTrivial_of_born (p : ℕ) [Fact p.Prime] {μ : ℝ} {α β : ℂ} (hs : α + β = (μ : ℂ)) (hm : α * β = 1) (k : ℕ)
    (hB : ∀ σ : ℝ, 1 < σ → Summable fun e : ℕ => ‖symPowCoef α β k e‖ ^ 2 * ((p : ℝ) ^ e) ^ (-σ)) :
    SymTrivial p α β k := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hs1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.2 hp1.le
  rcases satake_cases hs hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · intro j _
    rw [norm_mul, norm_pow, norm_pow, ha, hb, one_pow, one_pow, one_mul]
    exact hs1
  · set x := α.re with hxdef
    set y := β.re with hydef
    have ea : α = (x : ℂ) := Complex.ext rfl (by simp [ha])
    have eb : β = (y : ℂ) := Complex.ext rfl (by simp [hb])
    have hxy : x * y = 1 := by
      have := congrArg Complex.re hm
      simpa [Complex.mul_re, ha, hb] using this
    -- the sign
    set c : ℝ := if 0 < x then 1 else -1 with hc
    have hc2 : c ^ 2 = 1 := by rw [hc]; split_ifs <;> norm_num
    have hcx : x = c * |x| ∧ y = c * |y| := by
      have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hxy; exact zero_ne_one hxy
      rcases lt_or_gt_of_ne hx0 with h0 | h0
      · have hy0 : y < 0 := by nlinarith
        simp only [hc, if_neg (not_lt.2 h0.le), abs_of_neg h0, abs_of_neg hy0]
        constructor <;> ring
      · have hy0 : 0 < y := by nlinarith
        simp only [hc, if_pos h0, abs_of_pos h0, abs_of_pos hy0]
        constructor <;> ring
    have hnorm : ∀ e, ‖symPowCoef α β k e‖ = symPowCoef |x| |y| k e := fun e => by
      have ea' : α = (c : ℂ) * ((|x| : ℝ) : ℂ) := by rw [ea, ← Complex.ofReal_mul, ← hcx.1]
      have eb' : β = (c : ℂ) * ((|y| : ℝ) : ℂ) := by rw [eb, ← Complex.ofReal_mul, ← hcx.2]
      have h1 : symPowCoef α β k e = (c : ℂ) ^ (k * e) * ((symPowCoef |x| |y| k e : ℝ) : ℂ) := by
        rw [ea', eb', symPowCoef_smul]
        congr 1
        exact (map_symPowCoef Complex.ofRealHom |x| |y| k e).symm
      have hpos : 0 ≤ symPowCoef |x| |y| k e :=
        (pow_nonneg (abs_nonneg x) _).trans (symPowCoef_ge (abs_nonneg x) (abs_nonneg y) k e).1
      have hcn : ‖(c : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : |c| ^ 2 = 1 := by rw [sq_abs, hc2]
        nlinarith [abs_nonneg c]
      rw [h1, norm_mul, norm_pow, hcn, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    have hgeo : ∀ {M : ℝ}, 0 ≤ M → (∀ e, M ^ (k * e) ≤ symPowCoef |x| |y| k e) → M ^ k ≤ √(p : ℝ) := by
      intro M hM hge
      refine le_sqrt_of_geometric hp1 (pow_nonneg hM k) fun σ hσ => ?_
      refine Summable.of_nonneg_of_le (fun e => by positivity) (fun e => ?_) (hB σ hσ)
      rw [hnorm, ← Real.rpow_pow_comm hp0.le, mul_pow, ← pow_mul, ← pow_mul]
      gcongr
      rw [show k * (2 * e) = (k * e) * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hM _) (hge e) 2
    have hX := hgeo (abs_nonneg x) fun e => (symPowCoef_ge (abs_nonneg x) (abs_nonneg y) k e).1
    have hY := hgeo (abs_nonneg y) fun e => (symPowCoef_ge (abs_nonneg x) (abs_nonneg y) k e).2
    have habs : |x| * |y| = 1 := by rw [← abs_mul, hxy, abs_one]
    intro j hj
    rw [ea, eb, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_pow]
    rcases le_total 1 |x| with h1 | h1
    · have hy1 : |y| ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
        rwa [mul_one, mul_comm, habs] at this
      calc |x| ^ (k - j) * |y| ^ j ≤ |x| ^ (k - j) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy1) (by positivity)
        _ ≤ |x| ^ k := by rw [mul_one]; exact pow_le_pow_right₀ h1 (Nat.sub_le k j)
        _ ≤ √(p : ℝ) := hX
    · have hy1 : 1 ≤ |y| := by
        have := mul_le_mul_of_nonneg_right h1 (abs_nonneg y)
        rwa [habs, one_mul] at this
      calc |x| ^ (k - j) * |y| ^ j ≤ 1 * |y| ^ j :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg x) h1) (by positivity)
        _ ≤ |y| ^ k := by rw [one_mul]; exact pow_le_pow_right₀ hy1 hj
        _ ≤ √(p : ℝ) := hY

/-- **Born positivity at rung `k`**, for every odd Hecke wave: a sequence `A` with `A(p^e) = h_e(α^k, α^{k−1}β, …, β^k)` at
every prime (for every Satake pair of the wave at `p`), the Hecke eigenvalues of the wave's `k`-th symmetric power, whose
Rankin–Selberg series `∑ |A(n)|² n^{−σ}` converges for every `σ > 1`. For `k = 1` this is the Born density `|ψ|²` of the
Bianchi IX state integrated against the Eisenstein series (`symPowBorn_one`). For `k ≥ 2` it is what the Rankin–Selberg
integral of a `GL(k + 1)` state with these eigenvalues would give: the `k`-th symmetric power read as a normalisable state of the
`T^{k+1}` universe, with superspace `SL(k+1, ℤ)\SL(k+1, ℝ)/SO(k+1)`, and its Born positivity.

Caveat: at one prime the statement is the rung itself (`symTrivial_of_born`; conversely the trivial bound makes the local
series converge); its content for `k ≥ 2` is the existence of the `GL(k + 1)` state, the symmetric-power lift. -/
def SymPowBorn (k : ℕ) : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∃ A : ℕ → ℂ,
    (∀ p : ℕ, p.Prime → ∀ α β : ℂ, α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ) → α * β = 1 →
      ∀ e : ℕ, A (p ^ e) = symPowCoef α β k e) ∧
    ∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖A n‖ ^ 2 * (n : ℝ) ^ (-σ)

/-- **Born positivity of the Bianchi IX states is the first rung**: `SymPowBorn 1` holds for every odd Hecke wave, with
`A = b` the normalised Hecke eigenvalues, from the Rankin–Selberg bound `HeckeWave.rankin_pole_bound`. -/
theorem symPowBorn_one : SymPowBorn 1 := by
  intro ψ s lam h
  obtain ⟨C₁, b, -, hb, -, -, hbp, hsum, -⟩ := h.rankin_pole_bound
  refine ⟨b, fun p hp α β hs hm e => ?_, hsum⟩
  have hreal : ((lam p).re : ℂ) = lam p := Complex.ext rfl (by simp [h.lam_real hp])
  have hs' : α + β = b p := by
    rw [hs, hbp p hp]
    push_cast
    rw [hreal]
  rw [heckeRec_pow_eq_symTrace hb hp hs' hm e, symPowCoef_one]

/-- **Born positivity at rung `k` gives the trivial bound on the `k`-th symmetric power**, for every wave and prime. -/
theorem symTrivial_of_symPowBorn {k : ℕ} (hB : SymPowBorn k) (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] {α β : ℂ}
    (hs : α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) : SymTrivial p α β k := by
  obtain ⟨A, hA, hsum⟩ := hB ψ s lam h
  refine symTrivial_of_born p hs hm k fun σ hσ => ?_
  have hinj : Function.Injective fun e : ℕ => p ^ e := Nat.pow_right_injective (Fact.out : p.Prime).two_le
  refine ((hsum σ hσ).comp_injective hinj).congr fun e => ?_
  simp only [Function.comp_apply, hA p Fact.out α β hs hm e, Nat.cast_pow]

/-- The first rung again, from Born positivity (`symPowBorn_one`) instead of the norm of `T_p`. -/
theorem symTrivial_one_born (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] {α β : ℂ}
    (hs : α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) : SymTrivial p α β 1 :=
  symTrivial_of_symPowBorn symPowBorn_one h p hs hm

/-- **Born positivity at every rung is Ramanujan–Petersson**: `(∀ k, SymPowBorn k) → RamanujanPetersson`, through
Langlands' argument (`RH.GravityLaw.WaveRamanujan.rp_iff_symTrivial`). -/
theorem rp_of_symPowBorn (hB : ∀ k, SymPowBorn k) : RH.GravityLaw.WaveRamanujan.RamanujanPetersson :=
  RH.GravityLaw.WaveRamanujan.rp_iff_symTrivial.2 fun _ _ _ h p _ _ _ hs hm k => symTrivial_of_symPowBorn (hB k) h p hs hm

/-! ## 9. The exponent, and the inputs that stop the next ones -/

/-- **The exponent `θ` toward Ramanujan**: every Satake parameter of every odd Hecke wave at every prime is at most `p^θ`.
Proved for `θ = ½`, strictly at each prime (`ramanujanExponent_half`, `satake_lt_wave`); `θ = 0` is `RamanujanPetersson`
(`rp_iff_exponent_zero`). -/
def RamanujanExponent (θ : ℝ) : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ (p : ℕ) [Fact p.Prime] (α β : ℂ),
    α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ) → α * β = 1 → ‖α‖ ≤ (p : ℝ) ^ θ ∧ ‖β‖ ≤ (p : ℝ) ^ θ

/-- `θ = ½`, from the strict first rung. -/
theorem ramanujanExponent_half : RamanujanExponent (1 / 2) := by
  intro ψ s lam h p _ α β hs hm
  rw [← Real.sqrt_eq_rpow]
  exact ⟨(satake_lt_wave h p hs hm).1.le, (satake_lt_wave h p hs hm).2.le⟩

/-- **`RamanujanPetersson` is the exponent `0`.** -/
theorem rp_iff_exponent_zero : RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔ RamanujanExponent 0 := by
  constructor
  · intro hRP ψ s lam h p _ α β hs hm
    have hR := hRP ψ s lam h p Fact.out
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hμ : ((lam p).re / √(p : ℝ)) ^ 2 ≤ 4 := by
      rw [div_pow, Real.sq_sqrt hp0.le, div_le_iff₀ hp0]
      linarith
    obtain ⟨ha, hb⟩ := norm_satake_of_sq_le hs hm hμ
    rw [Real.rpow_zero, ha, hb]
    exact ⟨le_rfl, le_rfl⟩
  · intro h0
    refine RH.GravityLaw.WaveRamanujan.rp_iff_symTrivial.2 fun ψ s lam h p _ α β hs hm k j _ => ?_
    obtain ⟨ha, hb⟩ := h0 ψ s lam h p α β hs hm
    rw [Real.rpow_zero] at ha hb
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖α‖ ^ (k - j) * ‖β‖ ^ j ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) ha) (pow_le_one₀ (norm_nonneg _) hb) (by positivity) zero_le_one
      _ ≤ √(p : ℝ) := by
          rw [mul_one]
          exact Real.one_le_sqrt.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

/-- `SymTrivial p α β k` with `k ≥ 1` bounds the parameters by `p^{1/(2k)}`. -/
theorem le_rpow_of_symTrivial {p : ℕ} {α β : ℂ} {k : ℕ} (hk : 0 < k) (h : SymTrivial p α β k) :
    ‖α‖ ≤ (p : ℝ) ^ (1 / (2 * k : ℝ)) ∧ ‖β‖ ≤ (p : ℝ) ^ (1 / (2 * k : ℝ)) := by
  obtain ⟨ha, hb⟩ := symTrivial_pow h
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have key : ∀ {u : ℝ}, 0 ≤ u → u ^ k ≤ √(p : ℝ) → u ≤ (p : ℝ) ^ (1 / (2 * k : ℝ)) := by
    intro u hu hle
    calc u = (u ^ k) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu, mul_one_div_cancel hk', Real.rpow_one]
      _ ≤ (√(p : ℝ)) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = (p : ℝ) ^ (1 / (2 * k : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg p)]
          congr 1
          field_simp
  exact ⟨key (norm_nonneg _) ha, key (norm_nonneg _) hb⟩

/-- **Born positivity at rung `k ≥ 1` gives the exponent `1/(2k)`.** -/
theorem ramanujanExponent_of_symPowBorn {k : ℕ} (hk : 0 < k) (hB : SymPowBorn k) :
    RamanujanExponent (1 / (2 * k : ℝ)) := fun _ _ _ h p _ _ _ hs hm =>
  le_rpow_of_symTrivial hk (symTrivial_of_symPowBorn hB h p hs hm)

/-- **The input that stops rung 2** (`θ = ¼`, Gelbart–Jacquet's lift with Jacquet–Shalika's bound): Born positivity of the
symmetric square as a `GL(3)` state, `SymPowBorn 2`. With it the exponent is `¼`. -/
theorem ramanujanExponent_quarter (hB : SymPowBorn 2) : RamanujanExponent (1 / 4) := by
  have h := ramanujanExponent_of_symPowBorn two_pos hB
  norm_num at h ⊢
  exact h

/-- **The input that stops `θ = 3/10`** (Luo–Rudnick–Sarnak 1995 for `GL(2)`: `θ ≤ ½ − 1/(2² + 1)`). For every wave, with
`b` its normalised Hecke eigenvalues: for every primitive nontrivial Dirichlet character `χ mod q`, the twisted Rankin–Selberg
function `L(2w, χ²) ∑_n |b(n)|² χ(n) n^{−w}` continues to an entire function bounded by `C (q(1 + |w|))^A` on
`0 ≤ Re w ≤ 2`, with `C`, `A` independent of `χ`. Not in the tree (the Gauss sums of `SymSqEntire` are the coefficients of the
half-integral weight Eisenstein series, not twists of the wave). The implication `TwistedRankinSelberg → RamanujanExponent (3/10)`,
their Landau-type argument over many `χ`, is not proved here. -/
def TwistedRankinSelberg : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∃ (b : ℕ → ℂ) (C A : ℝ), HeckeRec b ∧
    (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
        (∀ w : ℂ, 1 < w.re →
          G w = (χ ^ 2).LFunction (2 * w) * ∑' n : ℕ, ((‖b n‖ ^ 2 : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-w)) ∧
        ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 → ‖G w‖ ≤ C * ((q : ℝ) * (1 + ‖w‖)) ^ A

end RH.ColeyProblems

#print axioms RH.ColeyProblems.lam_lt
#print axioms RH.ColeyProblems.satake_lt_wave
#print axioms RH.ColeyProblems.norm_Hop_lt
#print axioms RH.ColeyProblems.vacuum_excluded
#print axioms RH.ColeyProblems.BianchiNine.HopK_U
#print axioms RH.ColeyProblems.BianchiNine.bianchiNine_strict_rung_one
#print axioms RH.ColeyProblems.vacuum_every_rung_iff
#print axioms RH.ColeyProblems.vacuum_every_rung_not_ramanujan
#print axioms RH.ColeyProblems.symPowBorn_one
#print axioms RH.ColeyProblems.symTrivial_of_symPowBorn
#print axioms RH.ColeyProblems.symTrivial_one_born
#print axioms RH.ColeyProblems.rp_of_symPowBorn
#print axioms RH.ColeyProblems.ramanujanExponent_half
#print axioms RH.ColeyProblems.rp_iff_exponent_zero
#print axioms RH.ColeyProblems.ramanujanExponent_of_symPowBorn
#print axioms RH.ColeyProblems.ramanujanExponent_quarter
