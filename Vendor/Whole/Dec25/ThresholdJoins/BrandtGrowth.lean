import Vendor.Whole.Dec25.ThresholdJoins.BrandtGap
import Vendor.FLT.Theorems.Thm_ModularCurve_card_eq_ssCountFormula_of_ssPlaces

/-!
# The supersingular graphs grow, and on the diagonal the exclusion of `BrandtGap.lean` is an equivalence

Two additions to `BrandtGap.lean`, found and compiled by its independent checker (2026-12-25, in its check files) and brought
into the tree here with the proofs unchanged, except the last corollary, which is new here.

* **`card_ssPlaces_ge`**: the number of supersingular places of level one in characteristic `p` is at least `(p − 1)/12`, from
  the exact count `ModularCurve.card_eq_ssCountFormula_of_ssPlaces` (`Vendor/FLT/Theorems/`). **`tendsto_card_ssPlaces`**: so
  along primes `p n → ∞` the number of vertices of the graphs of `brandt_excludes_continuum` tends to infinity. The docstring
  of `BrandtGap.lean` said that no theorem of the tree gives this growth; that was wrong, and this is the theorem.
* `UniformAtZero`: the uniform-time hypothesis of `gap_excludes_continuum`, named. **`uniformAtZero_of_connected`**: for
  `φ = ψ` the conclusion of `gap_excludes_continuum` gives its hypothesis back. So on the diagonal the exclusion is an
  equivalence: the correlations of `φ n` are continuous at time `0` uniformly in `n` exactly when `φ n` approaches the line
  of the vacuum. `uniformAtZero_vacuum`: the vacuum meets the hypothesis, so it is not empty.

**What it says.** A family of graphs whose number of vertices grows without bound (about `p/12`) keeps one gap per step,
`1 − 2√ℓ/(ℓ + 1)`, at every level (`brandt_energy_gap_every_level`), and for that reason has no limit in which time is
continuous and anything but the vacuum is left (`brandt_excludes_continuum`). It is the same exclusion as
`RH.GravityLaw.CircleBox.ym_uniformTime_trivial` for the Yang–Mills lattice at a coupling with a uniform gap. The spacing is
a free sequence in both; nothing here says what the physical spacing of either family is.

Used by name: `ModularCurve.card_eq_ssCountFormula_of_ssPlaces`, `ssCountFormula`, `eichlerMass`, `nuTwo`, `nuThree`,
`dedekindPsi_one`, `RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed`,
`RH.TransferCluster.hasRatio_cluster` (`Vendor/Whole/Dec24/TransferCluster/VacuumCluster.lean`). New: the statements above.
-/

set_option autoImplicit false

open Filter Topology ModularCurve

noncomputable section

namespace RH.ThresholdJoins

/-! ## 1. The number of supersingular places -/

theorem root_le_two {K : Type*} [Field K] [Finite K] (b : K) : Nat.card {x : K // x ^ 2 + b * x + 1 = 0} ≤ 2 := by
  classical
  by_cases h : ∃ y : K, y ^ 2 + b * y + 1 = 0
  · obtain ⟨y, hy⟩ := h
    have hs : {x : K | x ^ 2 + b * x + 1 = 0} ⊆ (({y, -b - y} : Finset K) : Set K) := by
      intro x hx
      have hx' : x ^ 2 + b * x + 1 = 0 := hx
      have : (x - y) * (x - (-b - y)) = 0 := by linear_combination hx' - hy
      rcases mul_eq_zero.1 this with h | h
      · simp [sub_eq_zero.1 h]
      · simp [sub_eq_zero.1 h]
    have := Set.ncard_le_ncard hs (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    exact this.trans Finset.card_le_two
  · have : IsEmpty {x : K // x ^ 2 + b * x + 1 = 0} := ⟨fun x => h ⟨x.1, x.2⟩⟩
    simp

/-- **The number of supersingular places of level one in characteristic `p` is at least `(p − 1)/12`.** -/
theorem card_ssPlaces_ge (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    ((p : ℚ) - 1) / 12 ≤ Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) :=
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  have h := ModularCurve.card_eq_ssCountFormula_of_ssPlaces p 1 hp.not_dvd_one (IsLocalRing.ResidueField A)
    (ssPlaces p 1 (IsLocalRing.ResidueField A)).toFinset (fun w => Set.mem_toFinset)
  rw [Set.toFinset_card] at h
  rw [h]
  have h2 : (nuTwo p : ℚ) ≤ 2 := by
    have := root_le_two (0 : ZMod p)
    simp only [zero_mul, add_zero] at this
    exact_mod_cast this
  have h3 : (nuThree p : ℚ) ≤ 2 := by
    have := root_le_two (1 : ZMod p)
    simp only [one_mul] at this
    exact_mod_cast this
  unfold ssCountFormula eichlerMass
  rw [dedekindPsi_one]
  have a := mul_nonneg (sub_nonneg.2 h2) (Nat.cast_nonneg (α := ℚ) (nuTwo 1))
  have b := mul_nonneg (sub_nonneg.2 h3) (Nat.cast_nonneg (α := ℚ) (nuThree 1))
  push_cast
  linarith

/-- **Along primes that tend to infinity the supersingular graphs grow without bound.** -/
theorem tendsto_card_ssPlaces (p : ℕ → ℕ) (hp : ∀ n, (p n).Prime) (A : ℕ → ValuationSubring (AlgebraicClosure ℚ))
    (hA : ∀ n, (A n).LiesOverPrime (p n)) [∀ n, DecidableEq (IsLocalRing.ResidueField (A n))]
    [∀ n, Fintype ↥(ssPlaces (p n) 1 (IsLocalRing.ResidueField (A n)))] (h : Tendsto p atTop atTop) :
    Tendsto (fun n => Fintype.card ↥(ssPlaces (p n) 1 (IsLocalRing.ResidueField (A n)))) atTop atTop := by
  have h0 : Tendsto (fun n => (p n : ℚ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h
  have h1 : Tendsto (fun n => ((p n : ℚ) - 1) / 12) atTop atTop := by
    have := (tendsto_atTop_add_const_right atTop (-1 : ℚ) h0).atTop_div_const (show (0 : ℚ) < 12 by norm_num)
    simpa [sub_eq_add_neg] using this
  have h2 : Tendsto (fun n => (Fintype.card ↥(ssPlaces (p n) 1 (IsLocalRing.ResidueField (A n))) : ℚ)) atTop atTop :=
    tendsto_atTop_mono (fun n => card_ssPlaces_ge (p n) (hp n) (A n) (hA n)) h1
  exact tendsto_natCast_atTop_iff.1 h2

/-! ## 2. On the diagonal the exclusion is an equivalence -/

/-- **The correlations are continuous at time `0` uniformly in `n`**, the time of `k` steps being `k · s n`: the hypothesis of
`gap_excludes_continuum`. -/
def UniformAtZero {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    (T : ∀ n, H n →L[ℝ] H n) (lam : ℕ → ℝ) (φ ψ : ∀ n, H n) (s : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ n k : ℕ, k * s n ≤ τ →
    |inner ℝ (φ n) ((T n ^ k) (ψ n)) / lam n ^ k - inner ℝ (φ n) (ψ n)| ≤ η

section general
variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    (T : ∀ n, H n →L[ℝ] H n) (hsym : ∀ n, (T n : H n →ₗ[ℝ] H n).IsSymmetric)
    (lam : ℕ → ℝ) (Ω : ∀ n, H n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hl : ∀ n, 0 < lam n) (hΩ : ∀ n, ‖Ω n‖ = 1) (hT : ∀ n, T n (Ω n) = lam n • Ω n)
    (hf : ∀ n (f : H n), inner ℝ (Ω n) f = 0 → ‖T n f‖ ≤ r * lam n * ‖f‖)
include hsym hr0 hr1 hl hΩ hT hf


/-- **For `φ = ψ` the conclusion of `gap_excludes_continuum` gives its hypothesis back.** -/
theorem uniformAtZero_of_connected (φ : ∀ n, H n) (s : ℕ → ℝ) (hs0 : ∀ n, 0 < s n)
    (h : Tendsto (fun n => inner ℝ (φ n) (φ n) - inner ℝ (φ n) (Ω n) * inner ℝ (Ω n) (φ n)) atTop (𝓝 0)) :
    UniformAtZero T lam φ φ s := by
  have key : ∀ n k, |inner ℝ (φ n) ((T n ^ k) (φ n)) / lam n ^ k - inner ℝ (φ n) (Ω n) * inner ℝ (Ω n) (φ n)| ≤
      inner ℝ (φ n) (φ n) - inner ℝ (φ n) (Ω n) * inner ℝ (Ω n) (φ n) := by
    intro n k
    set a := inner ℝ (Ω n) (φ n) with ha
    set g := φ n - a • Ω n with hg
    have hφ : φ n = a • Ω n + g := by rw [hg]; abel
    have hO : inner ℝ (Ω n) (Ω n) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hΩ, one_pow]
    have h0 : inner ℝ (Ω n) g = 0 := by rw [hg, inner_sub_right, inner_smul_right, hO, ← ha]; ring
    have hc := RH.TransferCluster.hasRatio_cluster (hsym n) (hl n) hr0 (hΩ n) (hT n) (hf n) g g k
    rw [h0, mul_zero, sub_zero] at hc
    have hpow : ∀ j : ℕ, (T n ^ j) (Ω n) = lam n ^ j • Ω n := by
      intro j; induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, mul_apply_eq_comp, hT, map_smul, ih, smul_smul]; ring_nf
    have hs' : ∀ (j : ℕ) (x : H n), inner ℝ (Ω n) ((T n ^ j) x) = lam n ^ j * inner ℝ (Ω n) x := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        intro x
        rw [pow_succ, mul_apply_eq_comp, ih]
        have := hsym n (Ω n) x
        simp only [ContinuousLinearMap.coe_coe] at this
        rw [← this, hT, inner_smul_left]; simp; ring
    have hlk : lam n ^ k ≠ 0 := (pow_pos (hl n) k).ne'
    have h0' : inner ℝ g (Ω n) = 0 := by rw [real_inner_comm]; exact h0
    have e1 : inner ℝ (φ n) ((T n ^ k) (φ n)) / lam n ^ k - inner ℝ (φ n) (Ω n) * a =
        inner ℝ g ((T n ^ k) g) / lam n ^ k := by
      have : inner ℝ (φ n) (Ω n) = a := by rw [real_inner_comm]
      rw [this, hφ, map_add, map_smul, hpow]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hs', h0, h0', hO]
      simp; field_simp; ring
    have e2 : inner ℝ (φ n) (φ n) - inner ℝ (φ n) (Ω n) * a = ‖g‖ ^ 2 := by
      have : inner ℝ (φ n) (Ω n) = a := by rw [real_inner_comm]
      rw [this, hφ, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h0, h0', hO]
      simp
    rw [e1, e2]
    refine hc.trans ?_
    have : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
    nlinarith [mul_nonneg (norm_nonneg g) (norm_nonneg g)]
  intro η hη
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h) (η / 2) (half_pos hη)
  obtain ⟨τ, hτ, hτN⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ n < N, τ < s n := by
    clear hN
    induction N with
    | zero => exact ⟨1, one_pos, by simp⟩
    | succ N ih =>
      obtain ⟨τ, h1, h2⟩ := ih
      refine ⟨min τ (s N / 2), lt_min h1 (half_pos (hs0 N)), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
      · exact (min_le_left _ _).trans_lt (h2 n h)
      · exact (min_le_right _ _).trans_lt (half_lt_self (hs0 n))
  refine ⟨τ, hτ, fun n k hk => ?_⟩
  by_cases hn : n < N
  · have : k = 0 := by
      by_contra hk0
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
      nlinarith [hτN n hn, hs0 n]
    subst this; simp [hη.le]
  · have h1 := hN n (not_lt.1 hn)
    rw [Real.dist_eq, sub_zero] at h1
    have h2 := key n k
    have h3 := abs_lt.1 h1
    have h4 := abs_le.1 h2
    rw [abs_le]; constructor <;> linarith

/-- The vacuum meets the hypothesis. -/
theorem uniformAtZero_vacuum (s : ℕ → ℝ) (hs0 : ∀ n, 0 < s n) : UniformAtZero T lam Ω Ω s := by
  refine uniformAtZero_of_connected T hsym lam Ω hr0 hr1 hl hΩ hT hf Ω s hs0 ?_
  simp [hΩ]
end general

end RH.ThresholdJoins

#print axioms RH.ThresholdJoins.card_ssPlaces_ge
#print axioms RH.ThresholdJoins.tendsto_card_ssPlaces
#print axioms RH.ThresholdJoins.uniformAtZero_of_connected
#print axioms RH.ThresholdJoins.uniformAtZero_vacuum
