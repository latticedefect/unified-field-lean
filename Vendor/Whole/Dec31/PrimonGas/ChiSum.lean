import Vendor.Whole.Dec31.PrimonGas.PrimeSum
import Vendor.Whole.Dec26.PrimesInAP.PrimesInAP
import Vendor.Whole.Nov21.DrhChallenge.DRHDoors
import Mathlib

/-!
# ChiSum: every nontrivial character's prime series converges right of the critical line

For a Dirichlet character `χ ≠ 1` the primes weighted by `χ` have no main term: by the tree's GRH,
`ψ(x, χ) = Σ_{n ≤ x} χ(n) Λ(n) = Σ_a χ(a) (ψ(x; N, a) − x/φ(N)) = O_χ(√x log² x)` (`RH.PrimesInAP.psiAP_bound_uniform`, the
main terms `x/φ(N)` cancelling in `Σ_a χ(a) = 0`), and `θ(x, χ) = Σ_{p ≤ x} χ(p) log p` differs from it by at most
`ψ(x) − θ(x) ≤ 2√x log x` (`thetaChi_bound`). Partial summation against `wt s u = u^{−s}/log u` (Mathlib's Abel summation
for the complex weights `χ(p) log p`, `chi_sum_abel`) then makes `Σ_{p ≤ x} χ(p) p^{−s}` converge locally uniformly on
`Re s > ½`, with no counterterm: the record's `RH.DRHDoors.PrimeSeriesRight`. The proof is `PrimeSum`'s for `ζ` with the
density term gone.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt

namespace RH.PrimonGas

open RH.BlowupReader.Line (wt wtD hasDerivAt_wt wtD_cont)

variable {N : ℕ} [NeZero N]

/-- The weights `χ(p) log p` at primes, `0` elsewhere. -/
def cChi (χ : DirichletCharacter ℂ N) (k : ℕ) : ℂ :=
  if k.Prime then χ (k : ZMod N) * (Real.log k : ℂ) else 0

/-- `θ(u, χ) = Σ_{p ≤ u} χ(p) log p`. -/
def thetaChi (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ := ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, cChi χ k

/-- `ψ(u, χ) = Σ_{n ≤ u} χ(n) Λ(n)`. -/
def psiChi (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ (n : ZMod N) * ((Λ n : ℝ) : ℂ)

/-- The partial sums of the record's prime series. -/
def chiSum (χ : DirichletCharacter ℂ N) (x : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), χ (p : ZMod N) * (p : ℂ) ^ (-s)

/-! ### Abel summation for the weights `χ(p) log p` -/

lemma chi_sum_abel (χ : DirichletCharacter ℂ N) (s : ℂ) {P Q : ℕ} (hP : 3 ≤ P) (hPQ : P ≤ Q) :
    ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, χ (p : ZMod N) * (p : ℂ) ^ (-s) =
      wt s Q * thetaChi χ Q - wt s P * thetaChi χ P - ∫ u in (P : ℝ)..Q, wtD s u * thetaChi χ u := by
  have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hsub : ∀ t ∈ Set.Icc (P : ℝ) Q, 1 < t := fun t ht => by linarith [ht.1]
  have hcont : ContinuousOn (wtD s) (Set.Icc (P : ℝ) Q) :=
    fun t ht => (wtD_cont s (hsub t ht)).continuousWithinAt
  have hderiv : Set.EqOn (wtD s) (deriv (wt s)) (Set.Icc (P : ℝ) Q) :=
    fun t ht => ((hasDerivAt_wt s (hsub t ht)).deriv).symm
  have hab := sum_mul_eq_sub_sub_integral_mul' (cChi χ) hPQ
    (fun t ht => (hasDerivAt_wt s (hsub t ht)).differentiableAt)
    ((hcont.integrableOn_Icc).congr_fun hderiv measurableSet_Icc)
  have hL : ∑ k ∈ Finset.Ioc P Q, wt s k * cChi χ k =
      ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, χ (p : ZMod N) * (p : ℂ) ^ (-s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold cChi wt
    split_ifs with hk
    · have : (Real.log k : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp
      push_cast
      ring
    · simp
  rw [← hL, hab, intervalIntegral.integral_of_le hPQ']
  simp only [thetaChi, Nat.floor_natCast]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [← hderiv ⟨ht.1.le, ht.2⟩]

/-! ### `θ(x, χ) = O(√x log² x)` from the tree's GRH -/

lemma sum_chi_residueClass (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ∑ a : ZMod N, χ a * ((ArithmeticFunction.vonMangoldt.residueClass a n : ℝ) : ℂ) =
      χ (n : ZMod N) * ((Λ n : ℝ) : ℂ) := by
  rw [Finset.sum_eq_single (n : ZMod N)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma psiChi_eq (χ : DirichletCharacter ℂ N) (u : ℝ) :
    psiChi χ u = ∑ a : ZMod N, χ a * ((RH.PrimesInAP.psiAP a u : ℝ) : ℂ) := by
  simp only [psiChi, RH.PrimesInAP.psiAP, RH.PrimesInAP.sumW]
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => (sum_chi_residueClass χ n).symm

lemma psiChi_eq_sub (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (u : ℝ) :
    psiChi χ u = ∑ a : ZMod N, χ a * ((RH.PrimesInAP.psiAP a u - u / N.totient : ℝ) : ℂ) := by
  rw [psiChi_eq]
  have h0 : ∑ a : ZMod N, χ a * ((u / N.totient : ℝ) : ℂ) = 0 := by
    rw [← Finset.sum_mul, MulChar.sum_eq_zero_of_ne_one hχ, zero_mul]
  push_cast at h0 ⊢
  simp only [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]

lemma thetaChi_eq (χ : DirichletCharacter ℂ N) (u : ℝ) :
    thetaChi χ u = ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, cChi χ k := by
  unfold thetaChi
  refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
  · simp only [Finset.mem_Icc] at hk ⊢; omega
  · have : k = 0 := by simp only [Finset.mem_Icc] at hk hk'; omega
    subst this
    simp [cChi, Nat.not_prime_zero]

lemma norm_thetaChi_sub_psiChi_le (χ : DirichletCharacter ℂ N) {u : ℝ} (hu : 1 ≤ u) :
    ‖thetaChi χ u - psiChi χ u‖ ≤ 2 * Real.sqrt u * Real.log u := by
  rw [thetaChi_eq, psiChi, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le hu)
  have hI : Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc 0 ⌊u⌋₊ := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter, ← hI]
  refine Finset.sum_le_sum fun n _ => ?_
  unfold cChi
  split_ifs with hp
  · simp [ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)

/-- **`θ(x, χ) = O(√x log² x)` for `χ ≠ 1`**, from the tree's GRH (`psiAP_bound_uniform`). -/
theorem thetaChi_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 16 ≤ u → ‖thetaChi χ u‖ ≤ K * (Real.sqrt u * Real.log u ^ 2) := by
  obtain ⟨C, hC, hAP⟩ := RH.PrimesInAP.psiAP_bound_uniform
  set W : ℝ := (1 + Real.log ((N : ℝ) + 1)) ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨N * (C * W) + 2, by positivity, fun u hu => ?_⟩
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hL1 : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hsq : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  set B : ℝ := C * W * Real.sqrt u * Real.log u ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hpsi : ‖psiChi χ u‖ ≤ N * B := by
    rw [psiChi_eq_sub χ hχ]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a : ZMod N, ‖χ a * ((RH.PrimesInAP.psiAP a u - u / N.totient : ℝ) : ℂ)‖ ≤ B := by
      intro a
      by_cases ha : IsUnit a
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := hAP N a ha u hu
        have h2 := DirichletCharacter.norm_le_one χ a
        calc ‖χ a‖ * |RH.PrimesInAP.psiAP a u - u / N.totient| ≤ 1 * B :=
              mul_le_mul h2 (by rw [hB, hW]; exact h1) (abs_nonneg _) zero_le_one
          _ = B := one_mul B
      · rw [χ.map_nonunit ha, zero_mul, norm_zero]; exact hB0
    refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hdiff := norm_thetaChi_sub_psiChi_le χ hu1
  have hlog : Real.log u ≤ Real.log u ^ 2 := by nlinarith
  calc ‖thetaChi χ u‖ = ‖psiChi χ u + (thetaChi χ u - psiChi χ u)‖ := by ring_nf
    _ ≤ ‖psiChi χ u‖ + ‖thetaChi χ u - psiChi χ u‖ := norm_add_le _ _
    _ ≤ N * B + 2 * Real.sqrt u * Real.log u := add_le_add hpsi hdiff
    _ ≤ N * B + 2 * (Real.sqrt u * Real.log u ^ 2) := by
        have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * Real.sqrt u)
        linarith
    _ = (N * (C * W) + 2) * (Real.sqrt u * Real.log u ^ 2) := by rw [hB]; ring

/-! ### The uniform Cauchy bound -/

lemma chiSum_sub (χ : DirichletCharacter ℂ N) (s : ℂ) {P Q : ℕ} (hPQ : P ≤ Q) :
    chiSum χ Q s - chiSum χ P s =
      ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, χ (p : ZMod N) * (p : ℂ) ^ (-s) := by
  simp only [chiSum, Finset.sum_filter]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : P + 1 ≤ Q + 1), add_sub_cancel_left,
    Finset.Ico_add_one_add_one_eq_Ioc]

lemma norm_three (a b c : ℂ) : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have h1 := norm_sub_le (a - b) c
  have h2 := norm_sub_le a b
  linarith

/-- **The tail between two levels is `O(P^{−δ})`, uniformly on `Re s ≥ σ₀ > ½`, `‖s‖ ≤ S`.** -/
lemma chi_cauchy_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {σ0 S : ℝ} (hσ0 : 1 / 2 < σ0) (hS : 0 ≤ S) :
    ∃ c δ : ℝ, 0 < δ ∧ ∀ s : ℂ, σ0 ≤ s.re → ‖s‖ ≤ S → ∀ P Q : ℕ, 16 ≤ P → P ≤ Q →
      ‖chiSum χ Q s - chiSum χ P s‖ ≤ c * (P : ℝ) ^ (-δ) := by
  obtain ⟨K, hK, hθ⟩ := thetaChi_bound χ hχ
  set δ : ℝ := (σ0 - 1 / 2) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set K0 : ℝ := K * (4 / δ ^ 2) with hK0
  have hK0n : 0 ≤ K0 := by positivity
  refine ⟨2 * K0 + (S + 1) * K0 / δ, δ, hδ, fun s hs hsS P Q hP hPQ => ?_⟩
  have hP16 : (16 : ℝ) ≤ P := by exact_mod_cast hP
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hP0 : (0 : ℝ) < P := by linarith
  have hR : ∀ u : ℝ, 16 ≤ u → ‖thetaChi χ u‖ ≤ K0 * u ^ (1 / 2 + δ) := fun u hu => by
    refine (hθ u hu).trans ?_
    rw [hK0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_log_sq_le hδ (by linarith)) hK
  have hbd : ∀ u : ℝ, 16 ≤ u → ‖wt s u * thetaChi χ u‖ ≤ K0 * u ^ (-δ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [norm_mul]
    calc ‖wt s u‖ * ‖thetaChi χ u‖ ≤ u ^ (-s.re) * (K0 * u ^ (1 / 2 + δ)) :=
          mul_le_mul (norm_wt_le s (by linarith)) (hR u hu) (norm_nonneg _) (Real.rpow_nonneg hu0.le _)
      _ = K0 * u ^ (-s.re + (1 / 2 + δ)) := by rw [Real.rpow_add hu0 (-s.re) (1 / 2 + δ)]; ring
      _ ≤ K0 * u ^ (-δ) :=
          mul_le_mul_of_nonneg_left (rpow_le_of_le (by linarith) (by linarith)) hK0n
  have hint : ∀ u : ℝ, 16 ≤ u → ‖wtD s u * thetaChi χ u‖ ≤ (S + 1) * K0 * u ^ (-1 - δ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [norm_mul]
    calc ‖wtD s u‖ * ‖thetaChi χ u‖ ≤ ((S + 1) * u ^ (-s.re - 1)) * (K0 * u ^ (1 / 2 + δ)) := by
          refine mul_le_mul ((norm_wtD_le' s (by linarith)).trans ?_) (hR u hu) (norm_nonneg _) (by positivity)
          gcongr
      _ = (S + 1) * K0 * u ^ (-s.re - 1 + (1 / 2 + δ)) := by
          rw [Real.rpow_add hu0 (-s.re - 1) (1 / 2 + δ)]; ring
      _ ≤ (S + 1) * K0 * u ^ (-1 - δ) :=
          mul_le_mul_of_nonneg_left (rpow_le_of_le (by linarith) (by linarith)) (by positivity)
  have hmono : ∀ u : ℝ, (P : ℝ) ≤ u → u ^ (-δ) ≤ (P : ℝ) ^ (-δ) := fun u hu =>
    Real.rpow_le_rpow_of_nonpos hP0 hu (by linarith)
  rw [chiSum_sub χ s hPQ, chi_sum_abel χ s (by omega) hPQ]
  have h1 : ‖wt s Q * thetaChi χ Q‖ ≤ K0 * (P : ℝ) ^ (-δ) :=
    (hbd Q (by linarith)).trans (mul_le_mul_of_nonneg_left (hmono Q hPQ') hK0n)
  have h2 : ‖wt s P * thetaChi χ P‖ ≤ K0 * (P : ℝ) ^ (-δ) := hbd P hP16
  have h3 : ‖∫ u in (P : ℝ)..Q, wtD s u * thetaChi χ u‖ ≤ (S + 1) * K0 * ((P : ℝ) ^ (-δ) / δ) :=
    norm_integral_le_rpow (by positivity) hδ hP0 hPQ' fun u hu => hint u (by linarith [hu.1])
  refine (norm_three _ _ _).trans ?_
  calc _
    _ ≤ K0 * (P : ℝ) ^ (-δ) + K0 * (P : ℝ) ^ (-δ) + (S + 1) * K0 * ((P : ℝ) ^ (-δ) / δ) := by gcongr
    _ = (2 * K0 + (S + 1) * K0 / δ) * (P : ℝ) ^ (-δ) := by field_simp; ring

lemma chi_uniformCauchy (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ {s : ℂ | 1 / 2 < s.re}) : UniformCauchySeqOn (chiSum χ) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · intro u _
    exact Eventually.of_forall fun _ x hx => absurd hx (Set.notMem_empty x)
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨S, hS⟩ := hK.isBounded.exists_norm_le
  have hσ0 : 1 / 2 < x0.re := hKU hx0
  obtain ⟨c, δ, hδ, hc⟩ := chi_cauchy_bound χ hχ hσ0 (le_max_right S 0)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul c
    simpa using this
  obtain ⟨P0, hP0⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  have key : ∀ P Q : ℕ, max P0 16 ≤ P → P ≤ Q → ∀ s ∈ K, dist (chiSum χ Q s) (chiSum χ P s) < ε := by
    intro P Q hP hPQ s hs
    rw [dist_eq_norm]
    exact (hc s (hmin hs) ((hS s hs).trans (le_max_left _ _)) P Q (le_of_max_le_right hP) hPQ).trans_lt
      (hP0 P (le_of_max_le_left hP))
  refine ⟨max P0 16, fun m hm n hn s hs => ?_⟩
  rcases le_total n m with h | h
  · exact key n m hn h s hs
  · rw [dist_comm]; exact key m n hm h s hs

/-- **The prime series of every nontrivial character converges right of the line.** -/
theorem primeSeriesRight (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    RH.DRHDoors.PrimeSeriesRight N χ := by
  refine ⟨fun s => limUnder atTop (fun x : ℕ => chiSum χ x s), ?_⟩
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  show TendstoLocallyUniformlyOn (chiSum χ) _ atTop _
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  refine (chi_uniformCauchy χ hχ hK hKU).tendstoUniformlyOn_of_tendsto fun s hs => ?_
  have hc : CauchySeq (fun x : ℕ => chiSum χ x s) :=
    (chi_uniformCauchy χ hχ isCompact_singleton (Set.singleton_subset_iff.2 (hKU hs))).cauchySeq
      (Set.mem_singleton s)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

end RH.PrimonGas
