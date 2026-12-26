import Vendor.Whole.Dec14.GapSurvival.GapSurvival
import Vendor.Whole.Dec24.TransferCluster.TorusCluster
import Vendor.Whole.Dec25.PictureJoins.WalkRatio
import Vendor.Whole.Dec25.SpectralWeight.SmallBoxTwo

/-!
# The Arrhenius bound on the supersingular curves, at every prime level, and on the Yang–Mills torus

`1 − (weight of the lowest state) ≤ (number of other states) · e^{−gap · t}` in the thermal state at the inverse temperature `t`: the gap is the activation energy.

* **`family_arrhenius`**: for a half-step family with the bound of Ramanujan and `q > 1`: an orthonormal eigenbasis of the averaged step, energies `E = (q + 1)(1 − eigenvalue)`, one of them `0`, at the
  vacuum, all others between `(√q − 1)²` and `(√q + 1)²`, and `1 − gibbs E t i₀ ≤ (card − 1) e^{−(√q − 1)² t}` for `t ≥ 0`. From below the weight is at least
  `1 − 1/(1 + (card − 1) e^{−(√q + 1)² t})` (`weight_ge`).
* **`brandt_arrhenius_every_level`**: this for the supersingular Hecke matrix at every prime level `p` and every prime `ℓ ≠ p`, with nothing assumed.
* **`yangMills_arrhenius`**, `yangMills_arrhenius_fourteenth`, `yangMills_arrhenius_two_eighth`: a corollary of `RH.TransferCluster.box_spectrum`, which is already the theorem; here it is divided by
  the partition function: `1 − λ₀^L/Z ≤ x^(L/(2L₀))`, `x < 1`, on every torus of side `L ≥ 2L₀`. Every `N` for `0 ≤ β ≤ 1/14`, `SU(2)` for `0 ≤ β ≤ 1/8`.

**What it says in plain words.** On the supersingular graphs the activation energy depends on the Hecke prime `ℓ` and not on the level `p`; what depends on `p` is the number of states `H`. The two
bounds have the same form with `H − 1` in both, so the count is not slack: at a fixed `t` the lower bound goes to `1` as `H` grows, and the lowest state is held only from `t` of the size `log H` on. That
`H` grows with `p` is `RH.ThresholdJoins.tendsto_card_ssPlaces` (`ThresholdJoins/BrandtGrowth.lean`); that limit is not restated here. On the torus the period `L` is the inverse temperature, and no
count of states appears because the box controls the whole sum.

**What it does not say.** No constant is carried from one body to another, and no gap is proved here: the gaps are the bound of Ramanujan (`RH.FltInputs.ramanujan_every_level`) and the small box. The
thermal state is a list of weights on an eigenbasis; no dynamics brings a state to it. The Yang–Mills part is at strong coupling (small `β`) only; for `1/8 < β ≤ 2/5` the tree has the gap
(`uniformGap_two_fifths`, for `SU(2)`) and not the small box, so nothing is said there. `uniformGap_cluster` is decay of correlations in the vacuum, another statement.

**How thin.** `RH.GapSurvival.concentration` holds for any finite list of energies with a gap; given that, new are the eigenbasis with its one vacuum and its place at every level. Decay of correlations
at every level (`brandt_cluster_every_level_supplied`) and the energy inequality (`RH.ThresholdJoins.brandt_energy_gap_every_level`, `ThresholdJoins/BrandtGap.lean`) were there. At a level with one
supersingular place (`p = 2, 3, 5, 7, 13`) both sides are `0`. `RH.GapSurvival.massGap_concentration` is the same bound for a `BrandtTower`; the certified towers have a stand-in eigenvalue at odd `ℓ`,
here the matrix is Hecke's. The mathematics for any family is also in ym_gap (`energy_zero_or_ge`, `ham_kernel`, `classSpectrum_excited`, `.lake/ym_gap/YMGap/ClassCount.lean`), at another pin and
applied at level 167.

Used by name: `halfStepCLM`, `halfStepCLM_symm`, `halfStepCLM_vacuum`, `vacuum`, `norm_vacuum`, `norm_halfStepCLM_le`, `r_lt_one`, `nonempty_ssPlaces` (`PictureJoins/WalkRatio.lean`),
`one_sub_r_vendored` (`Vendor/Nov17/LatticeClasses.lean`), `gibbs`, `doublingDefect`, `gibbs_vacuum`, `partition_eq`, `concentration`, `doublingDefect_nonneg`, `doublingDefect_le`, `not_parallel`
(`Dec14/GapSurvival/GapSurvival.lean`), `ramanujan_every_level`, `modularCurve_heckeAlphaCIntegral_unconditional`, `modularCurve_heckeBetaCIntegral_unconditional` (`Dec23/FltInputs`), `box_spectrum`
(`Dec24/TransferCluster/TorusCluster.lean`), `SmallBox` (`Dec23/OneBox/OneBox.lean`), `smallBox_fourteenth` (`SpectralWeight/DoublingDefect.lean`), `smallBox_two_eighth`
(`SpectralWeight/SmallBoxTwo.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PictureJoins

open RH.GapSurvival (gibbs doublingDefect)
open YangMills (HalfStepFamily)

section family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An eigenvector of the averaged half-step with an eigenvalue other than `1` is orthogonal to the vacuum. -/
theorem inner_vacuum_eigen (F : HalfStepFamily ι) {v : EuclideanSpace ℝ ι} {μ : ℝ} (hv : halfStepCLM F v = μ • v) (hμ : μ ≠ 1) :
    inner ℝ (vacuum F) v = 0 := by
  have h : inner ℝ (halfStepCLM F (vacuum F)) v = inner ℝ (vacuum F) (halfStepCLM F v) := halfStepCLM_symm F (vacuum F) v
  rw [halfStepCLM_vacuum, hv, inner_smul_right] at h
  have h1 : (μ - 1) * inner ℝ (vacuum F) v = 0 := by linarith
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hμ)

/-- With the bound of Ramanujan every eigenvalue is `1` or at most `2√q/(q + 1)` in absolute value. -/
theorem eigen_one_or_le [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) {v : EuclideanSpace ℝ ι} (h0 : v ≠ 0) {μ : ℝ}
    (hv : halfStepCLM F v = μ • v) : μ = 1 ∨ |μ| ≤ F.r := by
  refine or_iff_not_imp_left.2 fun hμ => ?_
  have h := norm_halfStepCLM_le F hR v (inner_vacuum_eigen F hv hμ)
  rw [hv, norm_smul, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 h0)

/-- The eigenvalue `1` belongs to the vacuum's line alone. -/
theorem eigen_one_line [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (hq : 1 < F.q) {v : EuclideanSpace ℝ ι}
    (hv : halfStepCLM F v = v) : v = inner ℝ (vacuum F) v • vacuum F := by
  set w := v - inner ℝ (vacuum F) v • vacuum F with hw
  have h1 : inner ℝ (vacuum F) w = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_vacuum]; ring
  have h2 : halfStepCLM F w = w := by rw [hw, map_sub, map_smul, hv, halfStepCLM_vacuum]
  have h3 := norm_halfStepCLM_le F hR w h1
  rw [h2] at h3
  have h4 : ‖w‖ = 0 := by nlinarith [norm_nonneg w, r_lt_one F hq]
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

omit [DecidableEq ι] in
/-- With every energy at most `D` the thermal weight off the vacuum is at least that of `card − 1` states at the height `D`. -/
theorem weight_ge {E : ι → ℝ} {i₀ : ι} {D t : ℝ} (h0 : E i₀ = 0) (hD : ∀ i, E i ≤ D) (ht : 0 ≤ t) :
    1 - 1 / (1 + ((Fintype.card ι : ℝ) - 1) * Real.exp (-(D * t))) ≤ 1 - gibbs E t i₀ := by
  classical
  have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have h1 : ((Fintype.card ι : ℝ) - 1) * Real.exp (-(D * t)) ≤ ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(t * E i)) := by
    have h2 : ∑ _i ∈ Finset.univ.erase i₀, Real.exp (-(D * t)) = ((Fintype.card ι : ℝ) - 1) * Real.exp (-(D * t)) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i₀⟩), Nat.cast_one]
    rw [← h2]
    exact Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hD i) ht])
  have h3 : 0 ≤ ((Fintype.card ι : ℝ) - 1) * Real.exp (-(D * t)) := mul_nonneg (sub_nonneg.2 hc) (Real.exp_pos _).le
  rw [RH.GapSurvival.gibbs_vacuum h0, RH.GapSurvival.partition_eq h0]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _

/-- **The Arrhenius bound of a half-step family with the bound of Ramanujan.** The step has an orthonormal basis of eigenvectors. In the energies `E = (q + 1)(1 − eigenvalue)` one of them is the
vacuum, up to sign, with energy `0`; every other energy is at least `(√q − 1)²`, and all are at most `(√q + 1)²`; and at every inverse temperature `t ≥ 0` the thermal weight off the vacuum is at most
`(card − 1) e^{−(√q − 1)² t}`, with the doubling defect at most twice that, and at least `1 − 1/(1 + (card − 1) e^{−(√q + 1)² t})`, so the count in the prefactor is needed. -/
theorem family_arrhenius [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (hq : 1 < F.q) :
    ∃ (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (E : ι → ℝ) (i₀ : ι),
      (∀ i, halfStepCLM F (b i) = (1 - E i / ((F.q : ℝ) + 1)) • b i) ∧
      b i₀ = inner ℝ (vacuum F) (b i₀) • vacuum F ∧
      E i₀ = 0 ∧ (∀ i, i ≠ i₀ → (√(F.q : ℝ) - 1) ^ 2 ≤ E i) ∧ (∀ i, E i ≤ (√(F.q : ℝ) + 1) ^ 2) ∧
      ∀ t, 0 ≤ t → 1 - 1 / (1 + ((Fintype.card ι : ℝ) - 1) * Real.exp (-((√(F.q : ℝ) + 1) ^ 2 * t))) ≤ 1 - gibbs E t i₀ ∧
        1 - gibbs E t i₀ ≤ ((Fintype.card ι : ℝ) - 1) * Real.exp (-((√(F.q : ℝ) - 1) ^ 2 * t)) ∧
        0 ≤ doublingDefect E t ∧
        doublingDefect E t ≤ 2 * (((Fintype.card ι : ℝ) - 1) * Real.exp (-((√(F.q : ℝ) - 1) ^ 2 * t))) := by
  have hs := halfStepCLM_symm F
  have hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := (hs.eigenvectorBasis hn).reindex (Fintype.equivFin ι).symm
  let μ : ι → ℝ := fun i => hs.eigenvalues hn (Fintype.equivFin ι i)
  have hb : ∀ i, halfStepCLM F (b i) = μ i • b i := fun i => by
    have e : b i = hs.eigenvectorBasis hn (Fintype.equivFin ι i) := by simp [b]
    rw [e]
    exact hs.apply_eigenvectorBasis hn (Fintype.equivFin ι i)
  have hQ : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have hne : ∀ i, b i ≠ 0 := fun i => b.orthonormal.ne_zero i
  obtain ⟨i₀, hi₀⟩ : ∃ i, μ i = 1 := by
    by_contra h
    push Not at h
    have h1 : vacuum F = 0 := (b.sum_repr (vacuum F)).symm.trans (Finset.sum_eq_zero fun i _ => by
      rw [b.repr_apply_apply, real_inner_comm, inner_vacuum_eigen F (hb i) (h i), zero_smul])
    have h2 := norm_vacuum F
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  have line : ∀ i, μ i = 1 → b i = inner ℝ (vacuum F) (b i) • vacuum F := fun i hi =>
    eigen_one_line F hR hq (by rw [hb, hi, one_smul])
  have hE0 : ((F.q : ℝ) + 1) * (1 - μ i₀) = 0 := by rw [hi₀, sub_self, mul_zero]
  have hgap : ∀ i, i ≠ i₀ → (√(F.q : ℝ) - 1) ^ 2 ≤ ((F.q : ℝ) + 1) * (1 - μ i) := fun i hi => by
    rcases eigen_one_or_le F hR (hne i) (hb i) with h1 | h1
    · exact (RH.GapSurvival.not_parallel b.orthonormal.linearIndependent hi (line i h1) (line i₀ hi₀)).elim
    · have h2 := F.one_sub_r_vendored
      rw [eq_div_iff hQ.ne'] at h2
      rw [← h2, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (μ i)]) hQ.le
  have htop : ∀ i, ((F.q : ℝ) + 1) * (1 - μ i) ≤ (√(F.q : ℝ) + 1) ^ 2 := fun i => by
    rcases eigen_one_or_le F hR (hne i) (hb i) with h1 | h1
    · rw [h1, sub_self, mul_zero]; positivity
    · have h2 := F.one_sub_r_vendored
      rw [eq_div_iff hQ.ne'] at h2
      have h3 : √(F.q : ℝ) ^ 2 = F.q := Real.sq_sqrt (Nat.cast_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (μ i)] : 1 - μ i ≤ 1 + F.r) hQ.le
      nlinarith
  let E : ι → ℝ := fun i => ((F.q : ℝ) + 1) * (1 - μ i)
  refine ⟨b, E, i₀, fun i => ?_, line i₀ hi₀, hE0, hgap, htop, fun t ht =>
    ⟨weight_ge (E := E) hE0 htop ht, RH.GapSurvival.concentration (E := E) hE0 hgap ht, RH.GapSurvival.doublingDefect_nonneg (E := E) hE0 t,
      RH.GapSurvival.doublingDefect_le (E := E) hE0 hgap ht⟩⟩
  show halfStepCLM F (b i) = (1 - ((F.q : ℝ) + 1) * (1 - μ i) / ((F.q : ℝ) + 1)) • b i
  rw [hb, mul_div_cancel_left₀ _ hQ.ne', sub_sub_cancel]

end family

/-! ### Every prime level -/

section everyLevel

open ModularCurve

/-- **The Arrhenius bound on the supersingular curves, at every prime level, with nothing assumed.** For every prime `p`, every place of `ℚ̄` over `p` and every prime `ℓ ≠ p`, the supersingular
Hecke step at `ℓ` has an orthonormal eigenbasis in which one vector is the vacuum with energy `0`, every other energy `(ℓ + 1)(1 − eigenvalue)` is at least `(√ℓ − 1)²`, and at every inverse
temperature `t ≥ 0` the thermal weight off the vacuum is at most `(H − 1) e^{−(√ℓ − 1)² t}` and at least `1 − 1/(1 + (H − 1) e^{−(√ℓ + 1)² t})`, `H` the number of supersingular places. The activation energy does not depend on `p`; `H` does. -/
theorem brandt_arrhenius_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      ∃ (b : OrthonormalBasis ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ℝ
          (EuclideanSpace ℝ ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))))
        (E : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (i₀ : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))),
        (∀ i, halfStepCLM F (b i) = (1 - E i / (((ℓ : ℕ) : ℝ) + 1)) • b i) ∧
        b i₀ = inner ℝ (vacuum F) (b i₀) • vacuum F ∧
        E i₀ = 0 ∧ (∀ i, i ≠ i₀ → (√((ℓ : ℕ) : ℝ) - 1) ^ 2 ≤ E i) ∧ (∀ i, E i ≤ (√((ℓ : ℕ) : ℝ) + 1) ^ 2) ∧
        ∀ t, 0 ≤ t →
          1 - 1 / (1 + ((Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) : ℝ) - 1) *
            Real.exp (-((√((ℓ : ℕ) : ℝ) + 1) ^ 2 * t))) ≤ 1 - gibbs E t i₀ ∧
          1 - gibbs E t i₀ ≤ ((Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) : ℝ) - 1) *
            Real.exp (-((√((ℓ : ℕ) : ℝ) - 1) ^ 2 * t)) ∧
          0 ≤ doublingDefect E t ∧
          doublingDefect E t ≤ 2 * (((Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) : ℝ) - 1) *
            Real.exp (-((√((ℓ : ℕ) : ℝ) - 1) ^ 2 * t))) := by
  have := nonempty_ssPlaces p hp A hA
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  have h := family_arrhenius F hR (hq ▸ ℓ.2.one_lt)
  rw [hq] at h
  exact ⟨F, hq, hc, hm, h⟩

end everyLevel

/-! ### The Yang–Mills torus: a corollary of `box_spectrum` -/

section yangMills

open StatementsV3 RH.TransferOperator

/-- **The thermal weight off the vacuum of the Yang–Mills transfer operator**, from one small box: `box_spectrum` divided by the partition function. There are a side `L₀` and an `x < 1` such that on
every torus of side `L ≥ 2L₀` the transfer operator has a Hilbert basis of eigenvectors with a positive eigenvalue `λ₀` (the top one in `box_spectrum`; that clause is not repeated in this statement), the partition function is `∑ λ_i^L`, and `1 − λ₀^L/Z ≤ x^(L/(2L₀))`, the
division in the exponent being that of whole numbers. -/
theorem yangMills_arrhenius {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : RH.OneBox.SmallBox N β) :
    ∃ (L₀ : ℕ) (x : ℝ), 2 ≤ L₀ ∧ 0 < x ∧ x < 1 ∧ ∀ (L : ℕ) [NeZero L], 2 * L₀ ≤ L →
      ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (L2 (sliceHaar N L))) (lam : ι → ℝ) (i₀ : ι),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, transfer N L β (e i) = lam i • e i) ∧ 0 < lam i₀ ∧
        HasSum (fun i => lam i ^ L) (wilsonPartitionFunction N L β) ∧
        1 - lam i₀ ^ L / wilsonPartitionFunction N L β ≤ x ^ (L / (2 * L₀)) := by
  obtain ⟨L₀, hL₀, hbox⟩ := h
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hbox (by norm_num : (0 : ℝ) < 1 / 80))
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  refine ⟨L₀, 80 * u, hL₀, by linarith, by linarith, fun L _ hL => ?_⟩
  obtain ⟨ι, hι, e, lam, i₀, h1, h2, h3, -, h5, h6⟩ :=
    RH.TransferCluster.box_spectrum hβ hL₀ hu0 hu2 ((le_max_left _ _).trans hu1.le) L hL
  refine ⟨ι, hι, e, lam, i₀, h1, h2, h3, h5, ?_⟩
  have ha : 0 < lam i₀ ^ L := pow_pos h3 L
  have hZ : lam i₀ ^ L ≤ wilsonPartitionFunction N L β := le_hasSum h5 i₀ fun i _ => pow_nonneg (h1 i) L
  have hy : 0 ≤ (80 * u) ^ (L / (2 * L₀)) := by positivity
  rw [one_sub_div (ha.trans_le hZ).ne', div_le_iff₀ (ha.trans_le hZ)]
  exact h6.trans (mul_le_mul_of_nonneg_left hZ hy)

/-- `yangMills_arrhenius` with the small box supplied by `smallBox_fourteenth`: every `N`, `0 ≤ β ≤ 1/14`. -/
theorem yangMills_arrhenius_fourteenth (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) :
    ∃ (L₀ : ℕ) (x : ℝ), 2 ≤ L₀ ∧ 0 < x ∧ x < 1 ∧ ∀ (L : ℕ) [NeZero L], 2 * L₀ ≤ L →
      ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (L2 (sliceHaar N L))) (lam : ι → ℝ) (i₀ : ι),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, transfer N L β (e i) = lam i • e i) ∧ 0 < lam i₀ ∧
        HasSum (fun i => lam i ^ L) (wilsonPartitionFunction N L β) ∧
        1 - lam i₀ ^ L / wilsonPartitionFunction N L β ≤ x ^ (L / (2 * L₀)) :=
  yangMills_arrhenius hβ (RH.SpectralWeight.smallBox_fourteenth N hβ h)

/-- `yangMills_arrhenius` for `SU(2)`, `0 ≤ β ≤ 1/8`, the small box supplied by `smallBox_two_eighth`. -/
theorem yangMills_arrhenius_two_eighth {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) :
    ∃ (L₀ : ℕ) (x : ℝ), 2 ≤ L₀ ∧ 0 < x ∧ x < 1 ∧ ∀ (L : ℕ) [NeZero L], 2 * L₀ ≤ L →
      ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (L2 (sliceHaar 2 L))) (lam : ι → ℝ) (i₀ : ι),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, transfer 2 L β (e i) = lam i • e i) ∧ 0 < lam i₀ ∧
        HasSum (fun i => lam i ^ L) (wilsonPartitionFunction 2 L β) ∧
        1 - lam i₀ ^ L / wilsonPartitionFunction 2 L β ≤ x ^ (L / (2 * L₀)) :=
  yangMills_arrhenius hβ (RH.SpectralWeight.smallBox_two_eighth hβ h)

end yangMills

end RH.PictureJoins

#print axioms RH.PictureJoins.weight_ge
#print axioms RH.PictureJoins.family_arrhenius
#print axioms RH.PictureJoins.brandt_arrhenius_every_level
#print axioms RH.PictureJoins.yangMills_arrhenius
#print axioms RH.PictureJoins.yangMills_arrhenius_fourteenth
#print axioms RH.PictureJoins.yangMills_arrhenius_two_eighth
