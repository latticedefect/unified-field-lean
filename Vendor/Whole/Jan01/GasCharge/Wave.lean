import Vendor.Whole.Jan01.GasCharge.Neutral
import Vendor.Whole.Jan01.GasCharge.Pair
import Vendor.Whole.Dec26.WaveExplicit.Converse
import Vendor.Whole.Dec29.GLnWaves.Join
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Hartnoll and Yang's waves are charged gases of the primes, and need no counterterm

Tom, 2027-01-01: "now join Hartnoll and Yang's waves to the gas".

An odd Hecke wave `ψ` of the billiard (`RH.BilliardBound.HeckeWave ψ s lam`) has at each prime the eigenvalue `λ_p`, real
(`HeckeWave.lam_real`). Under Ramanujan's bound `λ_p = 2√p cos θ_p`, and at the prime `p` the wave is the one-prime gas of the
tree (`RH.FabricEntropy.gas`, Hartnoll and Yang's pair) with the two charges `e^{±iθ_p}`. The wave's `L`-function
`RH.WaveExplicit.Lw h` is entire, with `L(u) = Σ b(n) n^{−u}` on `Re u > 1` and its critical line at `Re u = ½`.

* **`wave_gas`**: if the wave has Ramanujan's bound and its zeros on the line, the gas of all the primes with these charges
  tends to `L(u)` at every `Re u > ½`, with nothing taken off:
  `∏_{p ≤ x} (1 − b(p) p^{−u} + p^{−2u})^{−1} → L(u)`.
* **`wave_gas_HY`**: in Hartnoll and Yang's units the quanta are `√p e^{±iθ_p}` at `p^{−s}`, and the gas tends to `L(s − ½)` at
  every `Re s > 1`.
* **`wave_potential`**: `λ_p = 2√p cosh(iθ_p)`: the charge is the imaginary chemical potential of
  `RH.ChemicalPotential.ramanujan_iff_imaginary`.
* **`every_wave_gas`**: for every wave of the billiard, from constantterm/gln's two statements (`RH.GLnWaves.ramanujan_of_gln`,
  `waveZerosOnLine_of_gln`; a named statement copied from an accepted Lean proof, so proved).
* **`glued_gas`**: the charges `p^{±iε}`, which a glue of one character forces (`RH.Glue.gl1_glue`; classically the charges
  of the Eisenstein series, the wave from the cusp), make two neutral gases, and need two counterterms (`neutral_gas`).

The steps. The wave's prime sum with square-root error (`RH.WaveExplicit.primeSum_bound`, from its zeros on the line) gives
`θ_ψ(x) = Σ_{p ≤ x} b(p) log p = O(√x log² x)` once the prime powers are taken off (`thetaA_bound`, with `|α_p^k + β_p^k| ≤ 2`);
partial summation makes `Σ_{p ≤ x} b(p) p^{−u}` converge on `Re u > ½` (`seriesA_tendsto`, `PrimonGas.ChiSum`'s proof for any
coefficients); the prime powers of each charge are absolutely summable there (`corrA_tendsto`); the Euler product on `Re u > 1`
and the identity theorem finish.

**What it teaches.** The gas of a wave is charged at every prime, and its two charges have no mean: it is a gas like
`charged_gas`, not like `boson_gas`. The neutral gas needs the density of its species taken off; the glue's gas needs it twice;
the waves of the billiard need nothing.

**Triviality.** That an `L`-function with GRH and Ramanujan has a convergent Euler product right of its critical line is
classical. New are the join of the one-prime gas to the wave, and that it holds for every wave of the table.

**Not here.** The line `Re u = ½` itself (`RH.DeepLine`, for characters only). Hartnoll and Yang's average over the spectrum.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology MeasureTheory Set

namespace RH.GasCharge

open RH.BlowupReader.Line (wt wtD hasDerivAt_wt wtD_cont)
open RH.PrimonGas (sqrt_log_sq_le norm_wt_le norm_wtD_le' rpow_le_of_le norm_integral_le_rpow norm_three)
open RH.FabricEntropy (gas gas_hasSum hecke_factor_split)
open RH.WavePrimeDoor (tpow satakeVM)
open RH.BilliardBound (HeckeWave)

/-! ## 1. A prime series with square-root error converges right of the line -/

/-- The weights `a(p) log p` at the primes, `0` elsewhere. -/
def primeWt (a : ℕ → ℂ) (k : ℕ) : ℂ := if k.Prime then a k * (Real.log k : ℂ) else 0

/-- `θ_a(u) = Σ_{p ≤ u} a(p) log p`. -/
def thetaA (a : ℕ → ℂ) (u : ℝ) : ℂ := ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, primeWt a k

/-- The partial sums `Σ_{p ≤ x} a(p) p^{−s}`. -/
def seriesA (a : ℕ → ℂ) (x : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), a p * (p : ℂ) ^ (-s)

lemma abelA (a : ℕ → ℂ) (s : ℂ) {P Q : ℕ} (hP : 3 ≤ P) (hPQ : P ≤ Q) :
    ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, a p * (p : ℂ) ^ (-s) =
      wt s Q * thetaA a Q - wt s P * thetaA a P - ∫ u in (P : ℝ)..Q, wtD s u * thetaA a u := by
  have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hsub : ∀ t ∈ Set.Icc (P : ℝ) Q, 1 < t := fun t ht => by linarith [ht.1]
  have hcont : ContinuousOn (wtD s) (Set.Icc (P : ℝ) Q) :=
    fun t ht => (wtD_cont s (hsub t ht)).continuousWithinAt
  have hderiv : Set.EqOn (wtD s) (deriv (wt s)) (Set.Icc (P : ℝ) Q) :=
    fun t ht => ((hasDerivAt_wt s (hsub t ht)).deriv).symm
  have hab := sum_mul_eq_sub_sub_integral_mul' (primeWt a) hPQ
    (fun t ht => (hasDerivAt_wt s (hsub t ht)).differentiableAt)
    ((hcont.integrableOn_Icc).congr_fun hderiv measurableSet_Icc)
  have hL : ∑ k ∈ Finset.Ioc P Q, wt s k * primeWt a k =
      ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, a p * (p : ℂ) ^ (-s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold primeWt wt
    split_ifs with hk
    · have : (Real.log k : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp
      push_cast
      ring
    · simp
  rw [← hL, hab, intervalIntegral.integral_of_le hPQ']
  simp only [thetaA, Nat.floor_natCast]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [← hderiv ⟨ht.1.le, ht.2⟩]

lemma seriesA_sub (a : ℕ → ℂ) (s : ℂ) {P Q : ℕ} (hPQ : P ≤ Q) :
    seriesA a Q s - seriesA a P s = ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, a p * (p : ℂ) ^ (-s) := by
  simp only [seriesA, Finset.sum_filter]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : P + 1 ≤ Q + 1), add_sub_cancel_left,
    Finset.Ico_add_one_add_one_eq_Ioc]

/-- **The tail between two levels is `O(P^{−δ})`, uniformly on `Re s ≥ σ₀ > ½`, `‖s‖ ≤ S`.** -/
lemma cauchyA (a : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ u : ℝ, 16 ≤ u → ‖thetaA a u‖ ≤ K * (Real.sqrt u * Real.log u ^ 2)) {σ0 S : ℝ} (hσ0 : 1 / 2 < σ0)
    (hS : 0 ≤ S) :
    ∃ c δ : ℝ, 0 < δ ∧ ∀ s : ℂ, σ0 ≤ s.re → ‖s‖ ≤ S → ∀ P Q : ℕ, 16 ≤ P → P ≤ Q →
      ‖seriesA a Q s - seriesA a P s‖ ≤ c * (P : ℝ) ^ (-δ) := by
  set δ : ℝ := (σ0 - 1 / 2) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set K0 : ℝ := K * (4 / δ ^ 2) with hK0
  have hK0n : 0 ≤ K0 := by positivity
  refine ⟨2 * K0 + (S + 1) * K0 / δ, δ, hδ, fun s hs hsS P Q hP hPQ => ?_⟩
  have hP16 : (16 : ℝ) ≤ P := by exact_mod_cast hP
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hP0 : (0 : ℝ) < P := by linarith
  have hR : ∀ u : ℝ, 16 ≤ u → ‖thetaA a u‖ ≤ K0 * u ^ (1 / 2 + δ) := fun u hu => by
    refine (hθ u hu).trans ?_
    rw [hK0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_log_sq_le hδ (by linarith)) hK
  have hbd : ∀ u : ℝ, 16 ≤ u → ‖wt s u * thetaA a u‖ ≤ K0 * u ^ (-δ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [norm_mul]
    calc ‖wt s u‖ * ‖thetaA a u‖ ≤ u ^ (-s.re) * (K0 * u ^ (1 / 2 + δ)) :=
          mul_le_mul (norm_wt_le s (by linarith)) (hR u hu) (norm_nonneg _) (Real.rpow_nonneg hu0.le _)
      _ = K0 * u ^ (-s.re + (1 / 2 + δ)) := by rw [Real.rpow_add hu0 (-s.re) (1 / 2 + δ)]; ring
      _ ≤ K0 * u ^ (-δ) :=
          mul_le_mul_of_nonneg_left (rpow_le_of_le (by linarith) (by linarith)) hK0n
  have hint : ∀ u : ℝ, 16 ≤ u → ‖wtD s u * thetaA a u‖ ≤ (S + 1) * K0 * u ^ (-1 - δ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [norm_mul]
    calc ‖wtD s u‖ * ‖thetaA a u‖ ≤ ((S + 1) * u ^ (-s.re - 1)) * (K0 * u ^ (1 / 2 + δ)) := by
          refine mul_le_mul ((norm_wtD_le' s (by linarith)).trans ?_) (hR u hu) (norm_nonneg _) (by positivity)
          gcongr
      _ = (S + 1) * K0 * u ^ (-s.re - 1 + (1 / 2 + δ)) := by
          rw [Real.rpow_add hu0 (-s.re - 1) (1 / 2 + δ)]; ring
      _ ≤ (S + 1) * K0 * u ^ (-1 - δ) :=
          mul_le_mul_of_nonneg_left (rpow_le_of_le (by linarith) (by linarith)) (by positivity)
  have hmono : ∀ u : ℝ, (P : ℝ) ≤ u → u ^ (-δ) ≤ (P : ℝ) ^ (-δ) := fun u hu =>
    Real.rpow_le_rpow_of_nonpos hP0 hu (by linarith)
  rw [seriesA_sub a s hPQ, abelA a s (by omega) hPQ]
  have h1 : ‖wt s Q * thetaA a Q‖ ≤ K0 * (P : ℝ) ^ (-δ) :=
    (hbd Q (by linarith)).trans (mul_le_mul_of_nonneg_left (hmono Q hPQ') hK0n)
  have h2 : ‖wt s P * thetaA a P‖ ≤ K0 * (P : ℝ) ^ (-δ) := hbd P hP16
  have h3 : ‖∫ u in (P : ℝ)..Q, wtD s u * thetaA a u‖ ≤ (S + 1) * K0 * ((P : ℝ) ^ (-δ) / δ) :=
    norm_integral_le_rpow (by positivity) hδ hP0 hPQ' fun u hu => hint u (by linarith [hu.1])
  refine (norm_three _ _ _).trans ?_
  calc _
    _ ≤ K0 * (P : ℝ) ^ (-δ) + K0 * (P : ℝ) ^ (-δ) + (S + 1) * K0 * ((P : ℝ) ^ (-δ) / δ) := by gcongr
    _ = (2 * K0 + (S + 1) * K0 / δ) * (P : ℝ) ^ (-δ) := by field_simp; ring

lemma uniformCauchyA (a : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ u : ℝ, 16 ≤ u → ‖thetaA a u‖ ≤ K * (Real.sqrt u * Real.log u ^ 2)) {T : Set ℂ} (hT : IsCompact T)
    (hTU : T ⊆ {s : ℂ | 1 / 2 < s.re}) : UniformCauchySeqOn (seriesA a) atTop T := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · intro u _
    exact Eventually.of_forall fun _ x hx => absurd hx (Set.notMem_empty x)
  obtain ⟨x0, hx0, hmin⟩ := hT.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨S, hS⟩ := hT.isBounded.exists_norm_le
  have hσ0 : 1 / 2 < x0.re := hTU hx0
  obtain ⟨c, δ, hδ, hc⟩ := cauchyA a hK hθ hσ0 (le_max_right S 0)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul c
    simpa using this
  obtain ⟨P0, hP0⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  have key : ∀ P Q : ℕ, max P0 16 ≤ P → P ≤ Q → ∀ s ∈ T, dist (seriesA a Q s) (seriesA a P s) < ε := by
    intro P Q hP hPQ s hs
    rw [dist_eq_norm]
    exact (hc s (hmin hs) ((hS s hs).trans (le_max_left _ _)) P Q (le_of_max_le_right hP) hPQ).trans_lt
      (hP0 P (le_of_max_le_left hP))
  refine ⟨max P0 16, fun m hm n hn s hs => ?_⟩
  rcases le_total n m with h | h
  · exact key n m hn h s hs
  · rw [dist_comm]; exact key m n hm h s hs

/-- **A prime series whose weights have square-root error converges right of the line.** -/
theorem seriesA_tendsto (a : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ u : ℝ, 16 ≤ u → ‖thetaA a u‖ ≤ K * (Real.sqrt u * Real.log u ^ 2)) :
    ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn (seriesA a) F atTop {s : ℂ | 1 / 2 < s.re} := by
  refine ⟨fun s => limUnder atTop (fun x : ℕ => seriesA a x s), ?_⟩
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro T hTU hT
  refine (uniformCauchyA a hK hθ hT hTU).tendstoUniformlyOn_of_tendsto fun s hs => ?_
  have hc : CauchySeq (fun x : ℕ => seriesA a x s) :=
    (uniformCauchyA a hK hθ isCompact_singleton (Set.singleton_subset_iff.2 (hTU hs))).cauchySeq
      (Set.mem_singleton s)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-! ## 2. The prime powers of a charge of size at most one -/

/-- `−log(1 − a(p) p^{−s}) − a(p) p^{−s}` at the primes, `0` elsewhere. -/
def corrA (a : ℕ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  if n.Prime then -Complex.log (1 - a n * (n : ℂ) ^ (-s)) - a n * (n : ℂ) ^ (-s) else 0

lemma norm_mul_cpow_le {a : ℕ → ℂ} (ha : ∀ n : ℕ, n.Prime → ‖a n‖ ≤ 1) {n : ℕ} (hn : n.Prime) {s : ℂ} {σ : ℝ}
    (hσ : σ ≤ s.re) : ‖a n * (n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-σ) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn.pos]
  simp only [Complex.neg_re]
  calc ‖a n‖ * (n : ℝ) ^ (-s.re) ≤ 1 * (n : ℝ) ^ (-σ) := by
        gcongr
        · exact ha n hn
        · exact_mod_cast hn.one_lt.le
    _ = (n : ℝ) ^ (-σ) := one_mul _

lemma norm_corrA_le {a : ℕ → ℂ} (ha : ∀ n : ℕ, n.Prime → ‖a n‖ ≤ 1) (n : ℕ) {s : ℂ} {σ : ℝ} (hσ0 : 1 / 2 ≤ σ)
    (hσ : σ ≤ s.re) : ‖corrA a n s‖ ≤ 2 * ((n : ℝ) ^ (-σ)) ^ 2 := by
  unfold corrA
  split_ifs with hp
  · have hz := norm_mul_cpow_le ha hp hσ
    have hz34 := le_trans hz (RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le hσ0)
    calc _ ≤ 2 * ‖a n * (n : ℂ) ^ (-s)‖ ^ 2 := RH.DRHDoors.norm_neg_log_one_sub_sub_le hz34
      _ ≤ 2 * ((n : ℝ) ^ (-σ)) ^ 2 := by gcongr
  · rw [norm_zero]; positivity

lemma corrA_tendsto {a : ℕ → ℂ} (ha : ∀ n : ℕ, n.Prime → ‖a n‖ ≤ 1) :
    TendstoLocallyUniformlyOn (fun (x : ℕ) (s : ℂ) => ∑ n ∈ Finset.range (x + 1), corrA a n s)
      (fun s => ∑' n, corrA a n s) atTop {s : ℂ | 1 / 2 < s.re} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact RH.DRHDoors.isOpen_re_gt_half]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨s₀, hs₀K, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  have hσ : 1 / 2 < s₀.re := hKU hs₀K
  exact RH.DRHDoors.tendstoUniformlyOn_succ (tendstoUniformlyOn_tsum_nat (RH.DRHDoors.summable_two_mul_rpow_sq hσ)
    (fun n s hs => norm_corrA_le ha n hσ.le (hmin hs)))

lemma one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) : 1 - z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma corrA_differentiableOn {a : ℕ → ℂ} (ha : ∀ n : ℕ, n.Prime → ‖a n‖ ≤ 1) (n : ℕ) :
    DifferentiableOn ℂ (corrA a n) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs' : 1 / 2 < s.re := hs
  unfold corrA
  by_cases hp : n.Prime
  · simp only [hp, if_true]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hc : DifferentiableAt ℂ (fun s : ℂ => a n * (n : ℂ) ^ (-s)) s :=
      (differentiableAt_neg_iff.mpr differentiableAt_id |>.const_cpow (Or.inl hn0)).const_mul _
    refine (((differentiableAt_const _).sub hc).clog ?_).neg.sub hc |>.differentiableWithinAt
    exact one_sub_mem_slitPlane ((norm_mul_cpow_le ha hp hs'.le).trans
      (RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le le_rfl))
  · simp only [hp, if_false]
    exact differentiableWithinAt_const _

/-- A product over all the primes, read on the primes below `n`. -/
theorem tendsto_primesBelow {f : ℕ → ℂ} {P : ℂ} (h : HasProd (fun p : Nat.Primes => f p) P) :
    Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, f p) atTop (𝓝 P) := by
  have hg : Tendsto (fun n : ℕ => (Nat.primesBelow n).subtype Nat.Prime) atTop atTop := by
    refine Filter.tendsto_atTop_finset_of_monotone (fun m n hmn => Finset.subset_iff.2 fun p hp => ?_)
      (fun p => ⟨(p : ℕ) + 1, ?_⟩)
    · rw [Finset.mem_subtype, Nat.mem_primesBelow] at hp ⊢
      exact ⟨lt_of_lt_of_le hp.1 hmn, hp.2⟩
    · rw [Finset.mem_subtype, Nat.mem_primesBelow]
      exact ⟨Nat.lt_succ_self _, p.2⟩
  have h' : Tendsto (fun S : Finset Nat.Primes => ∏ p ∈ S, f p) atTop (𝓝 P) := h
  refine (h'.comp hg).congr fun n => ?_
  show ∏ q ∈ (Nat.primesBelow n).subtype Nat.Prime, f q = ∏ p ∈ Nat.primesBelow n, f p
  rw [Finset.prod_subtype_eq_prod_filter,
    Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primesBelow hp]

/-! ## 3. The wave's two charges at each prime -/

/-- The wave's normalised eigenvalue `λ_p/√p`. -/
def heckeB (lam : ℕ → ℂ) (m : ℕ) : ℂ := lam m / (√(m : ℝ) : ℂ)

/-- The Satake angle `θ_p`: `λ_p = 2√p cos θ_p`. -/
def satAngle (lam : ℕ → ℂ) (p : ℕ) : ℝ := Real.arccos ((heckeB lam p).re / 2)

/-- The charge `e^{iθ_p}`. -/
def satA (lam : ℕ → ℂ) (p : ℕ) : ℂ := Complex.exp ((satAngle lam p : ℂ) * I)

/-- The charge `e^{−iθ_p}`. -/
def satB (lam : ℕ → ℂ) (p : ℕ) : ℂ := Complex.exp (-((satAngle lam p : ℂ) * I))

theorem norm_satA (lam : ℕ → ℂ) (p : ℕ) : ‖satA lam p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_satB (lam : ℕ → ℂ) (p : ℕ) : ‖satB lam p‖ = 1 := by
  rw [satB, ← neg_mul, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

theorem satA_mul_satB (lam : ℕ → ℂ) (p : ℕ) : satA lam p * satB lam p = 1 := by
  rw [satA, satB, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem tpow_sum {α β : ℂ} (hm : α * β = 1) : ∀ k, tpow (α + β) k = α ^ k + β ^ k
  | 0 => by norm_num [tpow]
  | 1 => by simp [tpow]
  | k + 2 => by
    rw [show tpow (α + β) (k + 2) = (α + β) * tpow (α + β) (k + 1) - tpow (α + β) k from rfl,
      tpow_sum hm (k + 1), tpow_sum hm k]
    linear_combination (α ^ k + β ^ k) * hm

theorem satakeVM_prime (b : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : satakeVM b p = b p * (Real.log p : ℂ) := by
  unfold satakeVM
  rw [if_pos hp.isPrimePow, hp.minFac_eq, hp.factorization_self, show tpow (b p) 1 = b p from rfl]

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

theorem heckeB_eq (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) :
    heckeB lam p = (((lam p).re / √(p : ℝ) : ℝ) : ℂ) := by
  have hl : lam p = ((lam p).re : ℂ) := Complex.ext (by simp) (by simp [h.lam_real hp])
  unfold heckeB
  conv_lhs => rw [hl]
  rw [Complex.ofReal_div]

theorem half_le (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {p : ℕ} (hp : p.Prime) :
    -1 ≤ (lam p).re / √(p : ℝ) / 2 ∧ (lam p).re / √(p : ℝ) / 2 ≤ 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsq : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have h4 : ((lam p).re / √(p : ℝ)) ^ 2 ≤ 2 ^ 2 := by
    rw [div_pow, hsq, div_le_iff₀ hp0]; linarith [hR p hp]
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' h4 (by norm_num)
  constructor <;> linarith

/-- **The two charges make the eigenvalue**: `e^{iθ_p} + e^{−iθ_p} = λ_p/√p`. -/
theorem sat_add (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {p : ℕ} (hp : p.Prime) :
    satA lam p + satB lam p = heckeB lam p := by
  obtain ⟨h1, h2⟩ := half_le hR hp
  have hre : (heckeB lam p).re = (lam p).re / √(p : ℝ) := by rw [heckeB_eq h hp, Complex.ofReal_re]
  have e1 : satA lam p = (Real.cos (satAngle lam p) : ℂ) + (Real.sin (satAngle lam p) : ℂ) * I := by
    rw [satA, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e2 : satB lam p = (Real.cos (satAngle lam p) : ℂ) - (Real.sin (satAngle lam p) : ℂ) * I := by
    rw [satB, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hc : Real.cos (satAngle lam p) = (lam p).re / √(p : ℝ) / 2 := by
    rw [satAngle, hre, Real.cos_arccos h1 h2]
  rw [e1, e2, heckeB_eq h hp, hc]
  push_cast
  ring

theorem norm_tpow_le_two (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {p : ℕ}
    (hp : p.Prime) (k : ℕ) : ‖tpow (heckeB lam p) k‖ ≤ 2 := by
  rw [← sat_add h hR hp, tpow_sum (satA_mul_satB lam p)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, norm_pow, norm_satA, norm_satB, one_pow]
  norm_num

/-- At a prime power the wave's von Mangoldt coefficient is at most twice Mangoldt's. -/
theorem norm_satakeVM_le (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) (n : ℕ) :
    ‖satakeVM (heckeB lam) n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  unfold satakeVM
  split_ifs with hn
  · have hp := Nat.minFac_prime hn.ne_one
    have hl : 0 ≤ Real.log n.minFac := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right (norm_tpow_le_two h hR hp _) hl
  · simp

lemma thetaA_eq (a : ℕ → ℂ) (u : ℝ) : thetaA a u = ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, primeWt a k := by
  unfold thetaA
  refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
  · simp only [Finset.mem_Icc] at hk ⊢; omega
  · have : k = 0 := by simp only [Finset.mem_Icc] at hk hk'; omega
    subst this
    simp [primeWt, Nat.not_prime_zero]

theorem norm_theta_sub_le (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {u : ℝ}
    (hu : 1 ≤ u) :
    ‖thetaA (heckeB lam) u - ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, satakeVM (heckeB lam) k‖ ≤
      2 * (2 * Real.sqrt u * Real.log u) := by
  rw [thetaA_eq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hu) zero_le_two)
  have hI : Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc 0 ⌊u⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter, ← hI, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hp : n.Prime
  · simp [primeWt, hp, satakeVM_prime _ hp]
  · simp only [primeWt, if_neg hp, zero_sub, norm_neg]
    rw [if_pos hp]
    exact norm_satakeVM_le h hR n

/-- **The wave's primes with their charges have square-root error**: `θ_ψ(u) = Σ_{p ≤ u} b(p) log p = O(√u log² u)`, from
the wave's zeros on the line. -/
theorem thetaA_bound (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    (hz : RH.WaveExplicit.OnLine ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 16 ≤ u → ‖thetaA (heckeB lam) u‖ ≤ K * (Real.sqrt u * Real.log u ^ 2) := by
  obtain ⟨C, hC, hP⟩ := RH.WaveExplicit.primeSum_bound h hz
  refine ⟨C + 4, by positivity, fun u hu => ?_⟩
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hN : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hNu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hN1 : (1 : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast (by omega : 1 ≤ ⌊u⌋₊)
  have hL1 : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hpsi : ‖∑ k ∈ Finset.Icc 1 ⌊u⌋₊, satakeVM (heckeB lam) k‖ ≤ C * (Real.sqrt u * Real.log u ^ 2) := by
    have h0 : ‖∑ k ∈ Finset.Icc 1 ⌊u⌋₊, satakeVM (heckeB lam) k‖ ≤
        C * Real.sqrt ⌊u⌋₊ * Real.log ⌊u⌋₊ ^ 2 := hP ⌊u⌋₊ hN
    refine h0.trans ?_
    have h1 : Real.sqrt ⌊u⌋₊ ≤ Real.sqrt u := Real.sqrt_le_sqrt hNu
    have h2 : Real.log ⌊u⌋₊ ≤ Real.log u := Real.log_le_log (by linarith) hNu
    have h3 : 0 ≤ Real.log ⌊u⌋₊ := Real.log_nonneg hN1
    have h4 : Real.log ⌊u⌋₊ ^ 2 ≤ Real.log u ^ 2 := pow_le_pow_left₀ h3 h2 2
    calc C * Real.sqrt ⌊u⌋₊ * Real.log ⌊u⌋₊ ^ 2 ≤ C * Real.sqrt u * Real.log u ^ 2 := by gcongr
      _ = C * (Real.sqrt u * Real.log u ^ 2) := by ring
  have hdiff := norm_theta_sub_le h hR hu1
  have hlog : Real.log u ≤ Real.log u ^ 2 := by nlinarith
  have hsq : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  calc ‖thetaA (heckeB lam) u‖ = ‖∑ k ∈ Finset.Icc 1 ⌊u⌋₊, satakeVM (heckeB lam) k +
        (thetaA (heckeB lam) u - ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, satakeVM (heckeB lam) k)‖ := by ring_nf
    _ ≤ ‖∑ k ∈ Finset.Icc 1 ⌊u⌋₊, satakeVM (heckeB lam) k‖ +
        ‖thetaA (heckeB lam) u - ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, satakeVM (heckeB lam) k‖ := norm_add_le _ _
    _ ≤ C * (Real.sqrt u * Real.log u ^ 2) + 2 * (2 * Real.sqrt u * Real.log u) := add_le_add hpsi hdiff
    _ ≤ C * (Real.sqrt u * Real.log u ^ 2) + 4 * (Real.sqrt u * Real.log u ^ 2) := by
        have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4 * Real.sqrt u)
        linarith
    _ = (C + 4) * (Real.sqrt u * Real.log u ^ 2) := by ring

/-! ## 4. The wave's gas -/

/-- **Hartnoll and Yang's wave is a charged gas of the primes, with nothing taken off.** If the wave has Ramanujan's bound
and its zeros on the line, then at every `Re u > ½` the gas of the primes with the charges `e^{±iθ_p}` tends to the wave's
`L(u)`: `∏_{p ≤ x} (1 − b(p) p^{−u} + p^{−2u})^{−1} → L(u)`. -/
theorem wave_gas (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    (hz : RH.WaveExplicit.OnLine ψ) {u : ℂ} (hu : 1 / 2 < u.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      (1 - heckeB lam p * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2)⁻¹) atTop (𝓝 (RH.WaveExplicit.Lw h u)) := by
  obtain ⟨K, hK, hθ⟩ := thetaA_bound h hR hz
  obtain ⟨F, hF⟩ := seriesA_tendsto (heckeB lam) hK hθ
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hUdef
  have hU : IsOpen U := RH.DRHDoors.isOpen_re_gt_half
  have hnA : ∀ n : ℕ, n.Prime → ‖satA lam n‖ ≤ 1 := fun n _ => (norm_satA lam n).le
  have hnB : ∀ n : ℕ, n.Prime → ‖satB lam n‖ ≤ 1 := fun n _ => (norm_satB lam n).le
  have hPd : ∀ x : ℕ, DifferentiableOn ℂ (seriesA (heckeB lam) x) U := by
    intro x
    show DifferentiableOn ℂ (fun z => ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      heckeB lam p * (p : ℂ) ^ (-z)) U
    refine DifferentiableOn.fun_sum (fun p hp => ?_)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    exact ((differentiable_neg.const_cpow (Or.inl hp0)).const_mul _).differentiableOn
  have hFd : DifferentiableOn ℂ F U := hF.differentiableOn (Eventually.of_forall hPd) hU
  have hCA := corrA_tendsto hnA
  have hCB := corrA_tendsto hnB
  have hCAd : DifferentiableOn ℂ (fun z => ∑' n, corrA (satA lam) n z) U :=
    hCA.differentiableOn (Eventually.of_forall fun x =>
      DifferentiableOn.fun_sum (fun n _ => corrA_differentiableOn hnA n)) hU
  have hCBd : DifferentiableOn ℂ (fun z => ∑' n, corrA (satB lam) n z) U :=
    hCB.differentiableOn (Eventually.of_forall fun x =>
      DifferentiableOn.fun_sum (fun n _ => corrA_differentiableOn hnB n)) hU
  set H : ℂ → ℂ := fun z => Complex.exp (-(F z) - ∑' n, corrA (satA lam) n z - ∑' n, corrA (satB lam) n z) with hH
  have hHd : DifferentiableOn ℂ H U := ((hFd.neg.sub hCAd).sub hCBd).cexp
  -- one prime: the factor is the exponential of its two charges
  have hfac : ∀ p : ℕ, p.Prime → ∀ z : ℂ, 1 / 2 < z.re →
      1 - heckeB lam p * (p : ℂ) ^ (-z) + ((p : ℂ) ^ (-z)) ^ 2 =
        Complex.exp (-(heckeB lam p * (p : ℂ) ^ (-z)) - corrA (satA lam) p z - corrA (satB lam) p z) := by
    intro p hp z hz'
    have hXa := (norm_mul_cpow_le hnA hp hz'.le).trans (RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le le_rfl)
    have hXb := (norm_mul_cpow_le hnB hp hz'.le).trans (RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le le_rfl)
    have ea : Complex.exp (Complex.log (1 - satA lam p * (p : ℂ) ^ (-z))) = 1 - satA lam p * (p : ℂ) ^ (-z) :=
      Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hXa))
    have eb : Complex.exp (Complex.log (1 - satB lam p * (p : ℂ) ^ (-z))) = 1 - satB lam p * (p : ℂ) ^ (-z) :=
      Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hXb))
    have e : -(heckeB lam p * (p : ℂ) ^ (-z)) - corrA (satA lam) p z - corrA (satB lam) p z =
        Complex.log (1 - satA lam p * (p : ℂ) ^ (-z)) + Complex.log (1 - satB lam p * (p : ℂ) ^ (-z)) := by
      simp only [corrA, if_pos hp]
      rw [← sat_add h hR hp]
      ring
    rw [e, Complex.exp_add, ea, eb, ← sat_add h hR hp]
    linear_combination (-(((p : ℂ) ^ (-z)) ^ 2)) * satA_mul_satB lam p
  -- all the primes: the factors follow `H`
  have hprod : ∀ z : ℂ, z ∈ U → Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      (1 - heckeB lam p * (p : ℂ) ^ (-z) + ((p : ℂ) ^ (-z)) ^ 2)) atTop (𝓝 (H z)) := by
    intro z hz'
    have hz'' : 1 / 2 < z.re := hz'
    have hG : ∀ x : ℕ, ∏ p ∈ Nat.primesBelow (x + 1), (1 - heckeB lam p * (p : ℂ) ^ (-z) + ((p : ℂ) ^ (-z)) ^ 2) =
        Complex.exp (-(seriesA (heckeB lam) x z) - ∑ n ∈ Finset.range (x + 1), corrA (satA lam) n z
          - ∑ n ∈ Finset.range (x + 1), corrA (satB lam) n z) := by
      intro x
      have hsA : ∑ n ∈ Finset.range (x + 1), corrA (satA lam) n z = ∑ p ∈ Nat.primesBelow (x + 1),
          (-Complex.log (1 - satA lam p * (p : ℂ) ^ (-z)) - satA lam p * (p : ℂ) ^ (-z)) := by
        rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]; rfl
      have hsB : ∑ n ∈ Finset.range (x + 1), corrA (satB lam) n z = ∑ p ∈ Nat.primesBelow (x + 1),
          (-Complex.log (1 - satB lam p * (p : ℂ) ^ (-z)) - satB lam p * (p : ℂ) ^ (-z)) := by
        rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]; rfl
      have hsS : seriesA (heckeB lam) x z = ∑ p ∈ Nat.primesBelow (x + 1), heckeB lam p * (p : ℂ) ^ (-z) := by
        rw [Nat.primesBelow_eq_filter_range]; rfl
      rw [hsA, hsB, hsS, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Complex.exp_sum]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp' := Nat.prime_of_mem_primesBelow hp
      rw [hfac p hp' z hz'']
      simp only [corrA, if_pos hp']
    simp_rw [hG]
    exact (Complex.continuous_exp.tendsto _).comp
      (((hF.tendsto_at hz').neg.sub (hCA.tendsto_at hz')).sub (hCB.tendsto_at hz'))
  -- `H · L = 1` on `Re z > 1` (the Euler product), hence on `U`
  obtain ⟨-, -, hb0, hbp, -, hEul, -⟩ := RH.WaveExplicit.euler_spec h
  have hbq : ∀ p : ℕ, p.Prime → RH.WaveExplicit.bw h p = heckeB lam p := hbp
  have key : ∀ z : ℂ, 1 < z.re → H z * RH.WaveExplicit.Lw h z = 1 := by
    intro z hz1
    have hzU : z ∈ U := by show 1 / 2 < z.re; linarith
    have h2 : Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
        (1 - heckeB lam p * (p : ℂ) ^ (-z) + ((p : ℂ) ^ (-z)) ^ 2)⁻¹) atTop (𝓝 (RH.WaveExplicit.Lw h z)) := by
      have e : RH.WaveExplicit.Lw h z = ∑' n : ℕ, RH.WaveExplicit.bw h n * (n : ℂ) ^ (-z) := by
        rw [RH.WaveExplicit.Lw_eq_LSeries h hz1]
        simp only [LSeries, LSeries.term_def₀ hb0]
      rw [e]
      refine ((tendsto_primesBelow (f := fun n : ℕ =>
        (1 - RH.WaveExplicit.bw h n * (n : ℂ) ^ (-z) + ((n : ℂ) ^ (-z)) ^ 2)⁻¹) (hEul z hz1)).comp
          (tendsto_add_atTop_nat 1)).congr fun x => ?_
      simp only [Function.comp_apply]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hbq p (Nat.prime_of_mem_primesBelow hp)]
    have h3 := (hprod z hzU).mul h2
    have h4 : ∀ x : ℕ, (∏ p ∈ Nat.primesBelow (x + 1), (1 - heckeB lam p * (p : ℂ) ^ (-z) + ((p : ℂ) ^ (-z)) ^ 2)) *
        (∏ p ∈ Nat.primesBelow (x + 1), (1 - heckeB lam p * (p : ℂ) ^ (-z) + ((p : ℂ) ^ (-z)) ^ 2)⁻¹) = 1 := by
      intro x
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun p hp => mul_inv_cancel₀ ?_)
      rw [hfac p (Nat.prime_of_mem_primesBelow hp) z (by linarith)]
      exact Complex.exp_ne_zero _
    simp_rw [h4] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds
  have hA' : AnalyticOnNhd ℂ (fun z => H z * RH.WaveExplicit.Lw h z) U :=
    (hHd.mul (RH.WaveExplicit.differentiable_Lw h).differentiableOn).analyticOnNhd hU
  have hB' : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
  have h2U : (2 : ℂ) ∈ U := by show 1 / 2 < (2 : ℂ).re; norm_num
  have hev : (fun z => H z * RH.WaveExplicit.Lw h z) =ᶠ[𝓝 2] (fun _ => (1 : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using key z hz
  have heq := hA'.eqOn_of_preconnected_of_eventuallyEq hB' (convex_halfSpace_re_gt (1 / 2)).isPreconnected h2U hev
  have huU : u ∈ U := hu
  have hHL : H u * RH.WaveExplicit.Lw h u = 1 := heq huU
  have hH0 : H u ≠ 0 := Complex.exp_ne_zero _
  have hL : RH.WaveExplicit.Lw h u = (H u)⁻¹ := eq_inv_of_mul_eq_one_right hHL
  rw [hL]
  refine ((hprod u huU).inv₀ hH0).congr fun x => ?_
  rw [Finset.prod_inv_distrib]

/-- **In Hartnoll and Yang's units**: the quanta `√p e^{±iθ_p}` at `p^{−s}`. At every `Re s > 1` the gas of all the primes tends
to `L(s − ½)`; the wave's critical line is `Re s = 1` here. -/
theorem wave_gas_HY (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    (hz : RH.WaveExplicit.OnLine ψ) {w : ℂ} (hw : 1 < w.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      ∑' n : ℕ × ℕ, gas ((p : ℂ) ^ (1 / 2 : ℂ) * satA lam p) ((p : ℂ) ^ (1 / 2 : ℂ) * satB lam p) ((p : ℂ) ^ (-w)) n)
      atTop (𝓝 (RH.WaveExplicit.Lw h (w - 1 / 2))) := by
  have hre : 1 / 2 < (w - 1 / 2).re := by
    have : (w - 1 / 2).re = w.re - 1 / 2 := by norm_num
    rw [this]; linarith
  refine (wave_gas h hR hz hre).congr fun x => ?_
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primesBelow hp
  have hX : ∀ c : ℂ, ‖c‖ = 1 → ‖c * (p : ℂ) ^ (-(w - 1 / 2))‖ < 1 := fun c hc => by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos hp'.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp'.one_lt) (by linarith)
  rw [gas_shift _ _ _ hp', (gas_hasSum (hX _ (norm_satA lam p)) (hX _ (norm_satB lam p))).tsum_eq,
    sat_add h hR hp', satA_mul_satB, one_mul]
  exact (one_div _).symm

/-- **The charge is an imaginary chemical potential**: `λ_p = 2√p cosh(iθ_p)`, the form of
`RH.ChemicalPotential.ramanujan_iff_imaginary`. -/
theorem wave_potential (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {p : ℕ}
    (hp : p.Prime) : lam p = 2 * (√(p : ℝ) : ℂ) * Complex.cosh ((satAngle lam p : ℂ) * I) := by
  obtain ⟨h1, h2⟩ := half_le hR hp
  have hre : (heckeB lam p).re = (lam p).re / √(p : ℝ) := by rw [heckeB_eq h hp, Complex.ofReal_re]
  have hl : lam p = ((lam p).re : ℂ) := Complex.ext (by simp) (by simp [h.lam_real hp])
  have hs : (√(p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.pos : (0 : ℝ) < p)).ne'
  rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, satAngle, hre, Real.cos_arccos h1 h2]
  have e : 2 * (√(p : ℝ) : ℂ) * (((lam p).re / √(p : ℝ) / 2 : ℝ) : ℂ) = ((lam p).re : ℂ) := by
    push_cast
    field_simp
  rw [e]
  exact hl

/-- **Every wave of the billiard is a charged gas of the primes**, on constantterm/gln's two statements. -/
theorem every_wave_gas (hE : RH.GLnWaves.EigenformSource) (hC : RH.GLnWaves.MaassCoefficients)
    (h : HeckeWave ψ s lam) {u : ℂ} (hu : 1 / 2 < u.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      (1 - heckeB lam p * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2)⁻¹) atTop (𝓝 (RH.WaveExplicit.Lw h u)) :=
  wave_gas h (RH.GLnWaves.ramanujan_of_gln hE hC ψ s lam h) (RH.GLnWaves.waveZerosOnLine_of_gln hE ψ s lam h) hu

/-- **The glue's charges `p^{±iε}` make two neutral gases**, and need two counterterms: at every `Re u > ½` the gas with
the density of species taken off at `u − iε` and at `u + iε` tends to `(u − iε − 1)ζ(u − iε)/(u − iε)` times the same at
`u + iε`. -/
theorem glued_gas (ε : ℝ) {u : ℂ} (hu : 1 / 2 < u.re) :
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow,
        ((1 - (p : ℂ) ^ ((ε : ℂ) * I) * (p : ℂ) ^ (-u)) * (1 - (p : ℂ) ^ (-((ε : ℂ) * I)) * (p : ℂ) ^ (-u)))⁻¹) *
        Complex.exp (-RH.DeepRH.EN N (u - ε * I) - RH.DeepRH.EN N (u + ε * I))) atTop
      (𝓝 (bare (u - ε * I) / (u - ε * I) * (bare (u + ε * I) / (u + ε * I)))) := by
  have h1 : 1 / 2 < (u - ε * I).re := by simpa using hu
  have h2 : 1 / 2 < (u + ε * I).re := by simpa using hu
  refine ((neutral_gas h1).mul (neutral_gas h2)).congr fun N => ?_
  have e : ∀ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(u - ε * I)))⁻¹ * (1 - (p : ℂ) ^ (-(u + ε * I)))⁻¹ =
      ((1 - (p : ℂ) ^ ((ε : ℂ) * I) * (p : ℂ) ^ (-u)) * (1 - (p : ℂ) ^ (-((ε : ℂ) * I)) * (p : ℂ) ^ (-u)))⁻¹ := by
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesBelow hp).ne_zero
    rw [← Complex.cpow_add _ _ hp0, ← Complex.cpow_add _ _ hp0, mul_inv]
    ring_nf
  rw [← Finset.prod_congr rfl e, Finset.prod_mul_distrib, sub_eq_add_neg (-RH.DeepRH.EN N (u - ε * I)),
    Complex.exp_add]
  ring

end RH.GasCharge
