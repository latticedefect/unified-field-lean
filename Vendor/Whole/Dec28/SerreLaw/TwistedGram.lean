import Vendor.Whole.Dec28.SerreLaw.FixedPair
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.IsPrimePow

/-!
# The thesis's fixed-pair consumer, on the supersingular networks

Tom, 2026-12-28: "fix it or find another route the wires and connects it".

The thesis consumes its fixed-pair input in one place, `RHClose.TwistedVFixedPairLimit.twistedClassError_tendsto_zero_of_fixedPairs`,
over its tower `InvolutedHeckeTower`, which is a `sorry` definition (`SupersingularTowerInput.tower`) and whose import cone
(`rhclose_port`, 719 modules, 160k lines with SpherePacking and PrimeNumberTheoremAnd) the tree does not build. That step uses
only Tannery's theorem for moving double sums, a Ward bound on the class error, and a summable majorant on the edge vectors.
Here it is ported tower-free and run on the supersingular networks of `FixedPair` (the thesis's levels, the least prime
`≥ j + 5`), with the FLT body's Hecke matrices:

* **`tendsto_moving_double_sum_zero`**: the thesis's Tannery lemma (`RHClose.MovingDoubleSumConvergence`), verbatim.
* **`abs_netError_le`**: the Ward bound on the networks, `|12/(p − 1) Tr V_m V_n − mass| ≤ 20 m n` for prime powers
  `m, n < p`: `V_{q^a} = N_{q^a}ᵀ` is nonnegative with column sums `ψ(q^a) ≤ 2 q^a` (`nmat_colsum`, every root supersingular),
  so `|Tr V_m V_n| ≤ h ψ(m) ψ(n)` (`trace_tt_le`), and `12h/(p − 1) ≤ 9/2`.
* **`twistedNetError_tendsto`**: for every family `e` of vectors in a real inner product space with `Σ n ‖e(n)‖ < ∞`, every
  sequence of phases `γ`, the twisted class error `Σ_{m,n < p} cos(γ (log m − log n)) · vClassError(m, n) ⟨v_m, v_n⟩ → 0`,
  `v_m = e(m)/√(q^{a−1} + q^a)`: `fixedPair_error` pointwise, the Ward bound as the majorant.
* **`twistedTraceGram_tendsto`**: so the networks' twisted `V`-trace Gram tends to the diagonal prime packing
  `Σ_{n prime power} ‖e(n)‖²`. For the thesis's Pólya edges `e(n) = primeEdgeLp f n` that sum is its `fullWeightedPrimeEnergy f`,
  the prime side of Weil's explicit formula in Pólya's form, and the summability is its `summable_pow5_primeEdge_norm`
  (`n⁵ ≥ n`): `RHClose.TwistedVEdgeTrace.twistedTraceGram_tendsto_fullPrime`, on the actual networks.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open Real Filter Topology Matrix AlgebraicCurve ModularCurve
open scoped RealInnerProductSpace

namespace RH.SerreLaw

open RH.PastExtremal RH.PastExtremal.HeckeMatrix RH.PastExtremal.SupersingularSerre

/-! ## Tannery for moving double sums (the thesis's `MovingDoubleSumConvergence`, verbatim) -/

theorem tendsto_moving_double_sum_zero {ι : Type*} [DecidableEq ι]
    (s : ℕ → Finset ι) (F : ℕ → ι → ι → ℝ)
    (w : ι → ℝ) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    (C : ℝ) (hC : 0 ≤ C)
    (hpoint : ∀ i j, Tendsto (fun k => F k i j) atTop (nhds 0))
    (hbound : ∀ k, ∀ i ∈ s k, ∀ j ∈ s k,
      |F k i j| ≤ C * w i * w j) :
    Tendsto (fun k => ∑ i ∈ s k, ∑ j ∈ s k, F k i j)
      atTop (nhds 0) := by
  classical
  let bound : ι × ι → ℝ := fun ij => C * w ij.1 * w ij.2
  have hsum : Summable bound := by
    have hp : Summable (fun ij : ι × ι => w ij.1 * w ij.2) :=
      hw.mul_of_nonneg hw hw0 hw0
    simpa [bound, mul_assoc] using hp.mul_left C
  let summand : ℕ → ι × ι → ℝ := fun k ij =>
    if ij.1 ∈ s k ∧ ij.2 ∈ s k then F k ij.1 ij.2 else 0
  have hpoint' (ij : ι × ι) :
      Tendsto (fun k => summand k ij) atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun k => |F k ij.1 ij.2|)
    · intro k
      simp only [summand, Real.norm_eq_abs]
      split_ifs <;> simp
    · simpa only [Real.norm_eq_abs] using
        (tendsto_zero_iff_norm_tendsto_zero.mp (hpoint ij.1 ij.2))
  have hbound' : ∀ᶠ k : ℕ in atTop, ∀ ij : ι × ι,
      ‖summand k ij‖ ≤ bound ij := by
    apply Eventually.of_forall
    intro k ij
    simp only [summand, Real.norm_eq_abs]
    split_ifs with h
    · exact hbound k ij.1 h.1 ij.2 h.2
    · simpa using (mul_nonneg (mul_nonneg hC (hw0 ij.1)) (hw0 ij.2))
  have hlim := tendsto_tsum_of_dominated_convergence hsum hpoint' hbound'
  have hsum_eq (k : ℕ) :
      (∑' ij : ι × ι, summand k ij) =
        ∑ i ∈ s k, ∑ j ∈ s k, F k i j := by
    rw [tsum_eq_sum (s := (s k) ×ˢ (s k))]
    · calc
        (∑ b ∈ (s k) ×ˢ (s k), summand k b) =
            ∑ i ∈ s k, ∑ j ∈ s k, summand k (i, j) :=
          Finset.sum_product (s k) (s k) (summand k)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          simp [summand, hi, hj]
    · intro ij hij
      have h : ¬ (ij.1 ∈ s k ∧ ij.2 ∈ s k) := by
        simpa [Finset.mem_product] using hij
      simp [summand, h]
  simpa only [hsum_eq, tsum_zero] using hlim

/-! ## Prime-power teeth (the thesis's `ValidTooth`, `toothNumber`, `primePowerLabels`) -/

def ValidTooth : Set (ℕ × ℕ) := {i | i.1.Prime ∧ 0 < i.2}

def toothNumber (i : ℕ × ℕ) : ℕ := i.1 ^ i.2

theorem toothNumber_injective : Function.Injective (fun i : ValidTooth => toothNumber i.1) := by
  intro i j h
  change i.1.1 ^ i.1.2 = j.1.1 ^ j.1.2 at h
  apply Subtype.ext
  have hip : i.1.1.Prime ∧ 0 < i.1.2 := i.2
  have hjp : j.1.1.Prime ∧ 0 < j.1.2 := j.2
  obtain ⟨hq, ha⟩ := Nat.Prime.pow_inj' hip.1 hjp.1 (Nat.ne_of_gt hip.2) (Nat.ne_of_gt hjp.2) h
  exact Prod.ext hq ha

def primePowerLabels (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range p) ×ˢ (Finset.range p)).filter (fun i => i.1.Prime ∧ 0 < i.2 ∧ i.1 ^ i.2 < p)

theorem mem_labels {p : ℕ} {i : ℕ × ℕ} (hi : i ∈ primePowerLabels p) : i.1.Prime ∧ 0 < i.2 ∧ i.1 ^ i.2 < p := by
  unfold primePowerLabels at hi
  exact (Finset.mem_filter.1 hi).2

/-- The mass of a tooth, `q^{a−1} + q^a`: the tree's count of non-backtracking walks of length `a`. -/
def toothMass (i : ℕ × ℕ) : ℝ := (i.1 : ℝ) ^ (i.2 - 1) + (i.1 : ℝ) ^ i.2

theorem toothMass_ge {i : ℕ × ℕ} (hi : i.1.Prime) : (1 : ℝ) ≤ toothMass i := by
  have h1 : (1 : ℝ) ≤ (i.1 : ℝ) ^ i.2 := one_le_pow₀ (by exact_mod_cast hi.one_lt.le)
  have h0 : (0 : ℝ) ≤ (i.1 : ℝ) ^ (i.2 - 1) := by positivity
  unfold toothMass
  linarith

theorem toothMass_le {i : ℕ × ℕ} (hi : i.1.Prime) : toothMass i ≤ 2 * (toothNumber i : ℝ) := by
  have hq : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi.one_lt.le
  have h : (i.1 : ℝ) ^ (i.2 - 1) ≤ (i.1 : ℝ) ^ i.2 := pow_le_pow_right₀ hq (Nat.sub_le _ _)
  unfold toothMass toothNumber
  push_cast
  linarith

/-- The cosine twist of the thesis, `cos(γ (log m − log n))`. -/
def twistKernel (γ : ℝ) (i k : ℕ × ℕ) : ℝ :=
  Real.cos (γ * (Real.log (toothNumber i : ℝ) - Real.log (toothNumber k : ℝ)))

theorem abs_twistKernel_le (γ : ℝ) (i k : ℕ × ℕ) : |twistKernel γ i k| ≤ 1 := Real.abs_cos_le_one _

theorem twistKernel_self (γ : ℝ) (i : ℕ × ℕ) : twistKernel γ i i = 1 := by simp [twistKernel]

/-- The normalized edge `e(q^a)/√(q^{a−1} + q^a)`. -/
def normEdge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : ℕ → E) (i : ℕ × ℕ) : E :=
  (Real.sqrt (toothMass i))⁻¹ • e (toothNumber i)

theorem norm_normEdge_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : ℕ → E) {i : ℕ × ℕ}
    (hi : i.1.Prime) : ‖normEdge e i‖ ≤ ‖e (toothNumber i)‖ := by
  have hm := toothMass_ge hi
  have hs : 1 ≤ Real.sqrt (toothMass i) := by rw [Real.one_le_sqrt]; exact hm
  unfold normEdge
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
  calc (Real.sqrt (toothMass i))⁻¹ * ‖e (toothNumber i)‖ ≤ 1 * ‖e (toothNumber i)‖ :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs) (norm_nonneg _)
    _ = ‖e (toothNumber i)‖ := one_mul _

theorem mass_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : ℕ → E) {i : ℕ × ℕ}
    (hi : i.1.Prime) : toothMass i * ⟪normEdge e i, normEdge e i⟫ = ‖e (toothNumber i)‖ ^ 2 := by
  have hm : 0 < toothMass i := lt_of_lt_of_le one_pos (toothMass_ge hi)
  rw [real_inner_self_eq_norm_sq, normEdge, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (Real.sqrt_pos.2 hm), mul_pow, inv_pow, Real.sq_sqrt hm.le, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

/-! ## The `V` matrices of the networks and their class error -/

/-- `V_{q^a} = c_a(T_q)` on the network at the `j`-th level. -/
def vMat (j : ℕ) (i : ℕ × ℕ) : Matrix (vert 0 j) (vert 0 j) ℝ :=
  if h : i.1.Prime then (haveI : NeZero i.1 := ⟨h.ne_zero⟩; cycMat (i.1 : ℝ) (ssStep 0 i.1 j) i.2) else 0

/-- The thesis's class error on the networks: `12/(p − 1) Tr V_m V_n` minus the mass. -/
def netError (j : ℕ) (i k : ℕ × ℕ) : ℝ :=
  12 / (((level 0 j : ℕ) : ℝ) - 1) * (vMat j i * vMat j k).trace - (if i = k then toothMass i else 0)

/-- **The fixed-pair limit**, in the thesis's coordinates. -/
theorem netError_tendsto {i k : ℕ × ℕ} (hi : i ∈ ValidTooth) (hk : k ∈ ValidTooth) :
    Tendsto (fun j => netError j i k) atTop (𝓝 0) := by
  have h := fixedPair_error ⟨i.1, hi.1⟩ ⟨k.1, hk.1⟩ hi.2 hk.2
  have hc : (if i.1 = k.1 ∧ i.2 = k.2 then (i.1 : ℝ) ^ (i.2 - 1) + (i.1 : ℝ) ^ i.2 else 0) =
      (if i = k then toothMass i else 0) := by
    by_cases hik : i = k
    · rw [if_pos ⟨congrArg Prod.fst hik, congrArg Prod.snd hik⟩, if_pos hik]
      rfl
    · rw [if_neg (fun h => hik (Prod.ext h.1 h.2)), if_neg hik]
  refine h.congr fun j => ?_
  unfold netError vMat
  rw [dif_pos hi.1, dif_pos hk.1, ← hc]

/-! ## The Ward bound on the networks -/

theorem nmat_nonneg {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K p] {n : ℕ}
    [NeZero n] (d : ModularPolynomialData n) (y x : ↥(ssPlaces p 1 K)) : 0 ≤ Nmat p K d y x := by
  unfold Nmat
  exact Nat.cast_nonneg _

/-- **The columns of `N_{q^a}` sum to `ψ(q^a)`**: every root of `Φ_{q^a}(j(x), Y)` is supersingular. -/
theorem nmat_colsum (q : Nat.Primes) (j m : ℕ) (hp5 : 5 ≤ level 0 j) (hqp : (q : ℕ) ≠ level 0 j) (x : vert 0 j) :
    haveI : NeZero ((q : ℕ) ^ m) := ⟨pow_ne_zero _ q.2.ne_zero⟩
    ∑ y, Nmat (level 0 j) (fld 0 j) (pd ((q : ℕ) ^ m)) y x = (dedekindPsi ((q : ℕ) ^ m) : ℝ) := by
  haveI : NeZero ((q : ℕ) ^ m) := ⟨pow_ne_zero _ q.2.ne_zero⟩
  have h := sum_roots_of (K := fld 0 j) hp5 (pd ((q : ℕ) ^ m)) x
    (fun r hr => ss_roots_pow q.2 hqp m (jv_mem x) hr) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [← h, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  rw [← (IsAlgClosed.splits (fibrePoly (pd ((q : ℕ) ^ m)).Φ (jv x))).natDegree_eq_card_roots,
    (HeckeRelation.fibrePoly_monic _ _).2]

/-- **`|Tr Aᵀ Bᵀ| ≤ h α β`** for nonnegative matrices with column sums `α` and `β`. -/
theorem trace_tt_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (hA0 : ∀ x y, 0 ≤ A x y) (hB0 : ∀ x y, 0 ≤ B x y)
    {α β : ℝ} (hA : ∀ x, ∑ y, A y x = α) (hB : ∀ x, ∑ y, B y x = β) :
    |(A.transpose * B.transpose).trace| ≤ Fintype.card ι * α * β := by
  have hexp : (A.transpose * B.transpose).trace = ∑ x, ∑ y, A y x * B x y := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply]
  have hnn : 0 ≤ ∑ x, ∑ y, A y x * B x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hA0 _ _) (hB0 _ _)
  have hBle : ∀ x y, B x y ≤ β := fun x y => by
    rw [← hB y]
    exact Finset.single_le_sum (f := fun x' => B x' y) (fun x' _ => hB0 x' y) (Finset.mem_univ x)
  rw [hexp, abs_of_nonneg hnn]
  calc ∑ x, ∑ y, A y x * B x y ≤ ∑ x, ∑ y, A y x * β :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hBle x y) (hA0 y x)
    _ = ∑ _x : ι, α * β := Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hA x]
    _ = Fintype.card ι * α * β := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem psi_le (q : Nat.Primes) {m : ℕ} (hm : m ≠ 0) :
    (dedekindPsi ((q : ℕ) ^ m) : ℝ) ≤ 2 * (((q : ℕ) ^ m : ℕ) : ℝ) := by
  rw [ModularCurve.dedekindPsi_prime_pow _ _ q.2 hm]
  have h : (q : ℕ) ^ (m - 1) ≤ (q : ℕ) ^ m := Nat.pow_le_pow_right q.2.pos (Nat.sub_le _ _)
  have h' : (((q : ℕ) ^ (m - 1) : ℕ) : ℝ) ≤ (((q : ℕ) ^ m : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

/-- **The Ward bound on the networks**: `|vClassError(m, n)| ≤ 20 m n` for prime powers `m, n < p`. -/
theorem abs_netError_le (j : ℕ) {i k : ℕ × ℕ} (hi : i ∈ primePowerLabels (level 0 j))
    (hk : k ∈ primePowerLabels (level 0 j)) :
    |netError j i k| ≤ 20 * (toothNumber i : ℝ) * (toothNumber k : ℝ) := by
  obtain ⟨hiP, hia, hilt⟩ := mem_labels hi
  obtain ⟨hkP, hka, hklt⟩ := mem_labels hk
  have h5 : 5 ≤ level 0 j := le_trans (by omega) (le_level 0 j)
  have hqi : i.1 < level 0 j := lt_of_le_of_lt (Nat.le_self_pow (by omega) _) hilt
  have hqk : k.1 < level 0 j := lt_of_le_of_lt (Nat.le_self_pow (by omega) _) hklt
  haveI : NeZero (i.1 ^ i.2) := ⟨pow_ne_zero _ hiP.ne_zero⟩
  haveI : NeZero (k.1 ^ k.2) := ⟨pow_ne_zero _ hkP.ne_zero⟩
  have hVi : vMat j i = (Nmat (level 0 j) (fld 0 j) (pd (i.1 ^ i.2))).transpose := by
    unfold vMat
    rw [dif_pos hiP]
    exact cyc_eq_nmat 0 ⟨i.1, hiP⟩ j i.2 h5 hqi.ne
  have hVk : vMat j k = (Nmat (level 0 j) (fld 0 j) (pd (k.1 ^ k.2))).transpose := by
    unfold vMat
    rw [dif_pos hkP]
    exact cyc_eq_nmat 0 ⟨k.1, hkP⟩ j k.2 h5 hqk.ne
  have htr := trace_tt_le (Nmat (level 0 j) (fld 0 j) (pd (i.1 ^ i.2))) (Nmat (level 0 j) (fld 0 j) (pd (k.1 ^ k.2)))
    (nmat_nonneg _) (nmat_nonneg _) (α := (dedekindPsi (i.1 ^ i.2) : ℝ)) (β := (dedekindPsi (k.1 ^ k.2) : ℝ))
    (nmat_colsum ⟨i.1, hiP⟩ j i.2 h5 hqi.ne) (nmat_colsum ⟨k.1, hkP⟩ j k.2 h5 hqk.ne)
  rw [← hVi, ← hVk] at htr
  -- the normalization
  have hP : (5 : ℝ) ≤ ((level 0 j : ℕ) : ℝ) := by exact_mod_cast h5
  have hp1 : (0 : ℝ) < ((level 0 j : ℕ) : ℝ) - 1 := by linarith
  have hcard := card_ssPlaces_le (p := level 0 j) (fld 0 j)
  have hratio : 12 / (((level 0 j : ℕ) : ℝ) - 1) * (Fintype.card (vert 0 j) : ℝ) ≤ 9 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp1]
    have : (Fintype.card (vert 0 j) : ℝ) ≤ (((level 0 j : ℕ) : ℝ) - 1) / 12 + 7 / 6 := hcard
    nlinarith
  have hψi := psi_le ⟨i.1, hiP⟩ (m := i.2) (by omega)
  have hψk := psi_le ⟨k.1, hkP⟩ (m := k.2) (by omega)
  have hni : (1 : ℝ) ≤ (toothNumber i : ℝ) := by
    unfold toothNumber; exact_mod_cast Nat.one_le_pow _ _ hiP.pos
  have hnk : (1 : ℝ) ≤ (toothNumber k : ℝ) := by
    unfold toothNumber; exact_mod_cast Nat.one_le_pow _ _ hkP.pos
  have hψi' : (dedekindPsi (i.1 ^ i.2) : ℝ) ≤ 2 * (toothNumber i : ℝ) := hψi
  have hψk' : (dedekindPsi (k.1 ^ k.2) : ℝ) ≤ 2 * (toothNumber k : ℝ) := hψk
  have hψi0 : (0 : ℝ) ≤ (dedekindPsi (i.1 ^ i.2) : ℝ) := Nat.cast_nonneg _
  have hψk0 : (0 : ℝ) ≤ (dedekindPsi (k.1 ^ k.2) : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 12 / (((level 0 j : ℕ) : ℝ) - 1) := by positivity
  have hT : |12 / (((level 0 j : ℕ) : ℝ) - 1) * (vMat j i * vMat j k).trace| ≤
      18 * (toothNumber i : ℝ) * (toothNumber k : ℝ) := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc 12 / (((level 0 j : ℕ) : ℝ) - 1) * |(vMat j i * vMat j k).trace|
        ≤ 12 / (((level 0 j : ℕ) : ℝ) - 1) * ((Fintype.card (vert 0 j) : ℝ) * (dedekindPsi (i.1 ^ i.2) : ℝ) *
            (dedekindPsi (k.1 ^ k.2) : ℝ)) := mul_le_mul_of_nonneg_left htr hc0
      _ = (12 / (((level 0 j : ℕ) : ℝ) - 1) * (Fintype.card (vert 0 j) : ℝ)) *
            ((dedekindPsi (i.1 ^ i.2) : ℝ) * (dedekindPsi (k.1 ^ k.2) : ℝ)) := by ring
      _ ≤ 9 / 2 * ((2 * (toothNumber i : ℝ)) * (2 * (toothNumber k : ℝ))) := by
          apply mul_le_mul hratio (mul_le_mul hψi' hψk' hψk0 (by linarith)) (mul_nonneg hψi0 hψk0) (by norm_num)
      _ = 18 * (toothNumber i : ℝ) * (toothNumber k : ℝ) := by ring
  have hM : |(if i = k then toothMass i else 0)| ≤ 2 * (toothNumber i : ℝ) * (toothNumber k : ℝ) := by
    split_ifs
    · rw [abs_of_nonneg (le_trans zero_le_one (toothMass_ge hiP))]
      have := toothMass_le hiP
      nlinarith
    · rw [abs_zero]; positivity
  unfold netError
  calc |12 / (((level 0 j : ℕ) : ℝ) - 1) * (vMat j i * vMat j k).trace - (if i = k then toothMass i else 0)|
      ≤ |12 / (((level 0 j : ℕ) : ℝ) - 1) * (vMat j i * vMat j k).trace| + |(if i = k then toothMass i else 0)| :=
        abs_sub _ _
    _ ≤ 18 * (toothNumber i : ℝ) * (toothNumber k : ℝ) + 2 * (toothNumber i : ℝ) * (toothNumber k : ℝ) :=
        add_le_add hT hM
    _ = 20 * (toothNumber i : ℝ) * (toothNumber k : ℝ) := by ring

/-! ## The twisted Gram -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The twisted class error tends to `0`** (`TwistedVFixedPairLimit.twistedClassError_tendsto_zero_of_fixedPairs`, on
the networks): for every edge family with `Σ n ‖e(n)‖ < ∞` and every sequence of phases. -/
theorem twistedNetError_tendsto (e : ℕ → E) (he : Summable fun n : ℕ => (n : ℝ) * ‖e n‖) (γ : ℕ → ℝ) :
    Tendsto (fun j => ∑ i ∈ primePowerLabels (level 0 j), ∑ k ∈ primePowerLabels (level 0 j),
      twistKernel (γ j) i k * netError j i k * ⟪normEdge e i, normEdge e k⟫) atTop (𝓝 0) := by
  classical
  let W : ℕ × ℕ → ℝ := ValidTooth.indicator fun i => (toothNumber i : ℝ) * ‖e (toothNumber i)‖
  have hWsum : Summable W := by
    have hs : Summable (fun i : ValidTooth => (toothNumber i.1 : ℝ) * ‖e (toothNumber i.1)‖) :=
      he.comp_injective toothNumber_injective
    exact (summable_subtype_iff_indicator (s := ValidTooth)).mp hs
  have hW0 (i : ℕ × ℕ) : 0 ≤ W i := by
    simp only [W]
    by_cases hi : i ∈ ValidTooth
    · rw [Set.indicator_of_mem hi]; positivity
    · rw [Set.indicator_of_notMem hi]
  let F : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun j i k =>
    if i ∈ ValidTooth ∧ k ∈ ValidTooth then twistKernel (γ j) i k * netError j i k * ⟪normEdge e i, normEdge e k⟫
    else 0
  have hpoint (i k : ℕ × ℕ) : Tendsto (fun j => F j i k) atTop (𝓝 0) := by
    by_cases h : i ∈ ValidTooth ∧ k ∈ ValidTooth
    · have hv := netError_tendsto h.1 h.2
      apply squeeze_zero_norm (a := fun j => |netError j i k| * |⟪normEdge e i, normEdge e k⟫|)
      · intro j
        simp only [F, if_pos h, Real.norm_eq_abs, abs_mul]
        have ht := abs_twistKernel_le (γ j) i k
        have h0 : 0 ≤ |netError j i k| * |⟪normEdge e i, normEdge e k⟫| := by positivity
        nlinarith [abs_nonneg (twistKernel (γ j) i k), abs_nonneg (netError j i k),
          abs_nonneg ⟪normEdge e i, normEdge e k⟫]
      · simpa only [zero_mul, Real.norm_eq_abs] using
          (tendsto_zero_iff_norm_tendsto_zero.mp hv).mul_const |⟪normEdge e i, normEdge e k⟫|
    · simpa only [F, if_neg h] using tendsto_const_nhds
  have hmajor (j : ℕ) (i : ℕ × ℕ) (hi : i ∈ primePowerLabels (level 0 j)) (k : ℕ × ℕ)
      (hk : k ∈ primePowerLabels (level 0 j)) : |F j i k| ≤ 20 * W i * W k := by
    obtain ⟨hiP, hia, -⟩ := mem_labels hi
    obtain ⟨hkP, hka, -⟩ := mem_labels hk
    have hvi : i ∈ ValidTooth := ⟨hiP, hia⟩
    have hvk : k ∈ ValidTooth := ⟨hkP, hka⟩
    have hinner : |⟪normEdge e i, normEdge e k⟫| ≤ ‖e (toothNumber i)‖ * ‖e (toothNumber k)‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_normEdge_le e hiP) (norm_normEdge_le e hkP) (norm_nonneg _) (norm_nonneg _))
    have herr := abs_netError_le j hi hk
    have ht := abs_twistKernel_le (γ j) i k
    simp only [F, W, if_pos (And.intro hvi hvk), Set.indicator_of_mem hvi, Set.indicator_of_mem hvk, abs_mul]
    have h1 : |twistKernel (γ j) i k| * |netError j i k| ≤ 20 * (toothNumber i : ℝ) * (toothNumber k : ℝ) := by
      nlinarith [abs_nonneg (twistKernel (γ j) i k), abs_nonneg (netError j i k)]
    calc |twistKernel (γ j) i k| * |netError j i k| * |⟪normEdge e i, normEdge e k⟫|
        ≤ (20 * (toothNumber i : ℝ) * (toothNumber k : ℝ)) * (‖e (toothNumber i)‖ * ‖e (toothNumber k)‖) :=
          mul_le_mul h1 hinner (abs_nonneg _) (by positivity)
      _ = 20 * ((toothNumber i : ℝ) * ‖e (toothNumber i)‖) * ((toothNumber k : ℝ) * ‖e (toothNumber k)‖) := by ring
  have hT := tendsto_moving_double_sum_zero (fun j => primePowerLabels (level 0 j)) F W hWsum hW0 20 (by norm_num)
    hpoint hmajor
  refine hT.congr fun j => Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hiP, hia, -⟩ := mem_labels hi
  obtain ⟨hkP, hka, -⟩ := mem_labels hk
  simp only [F, if_pos (And.intro (show i ∈ ValidTooth from ⟨hiP, hia⟩) (show k ∈ ValidTooth from ⟨hkP, hka⟩))]

/-- **The mass part is the diagonal prime packing**: the twisted mass Gram of the normalized edges is `Σ ‖e(n)‖²`. -/
theorem mass_gram (e : ℕ → E) (γ : ℝ) (s : Finset (ℕ × ℕ)) (hs : ∀ i ∈ s, i.1.Prime) :
    ∑ i ∈ s, ∑ k ∈ s, twistKernel γ i k * (if i = k then toothMass i else 0) * ⟪normEdge e i, normEdge e k⟫ =
      ∑ i ∈ s, ‖e (toothNumber i)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, twistKernel_self, one_mul, mass_inner_self e (hs i hi)]
  · intro k _ hki
    rw [if_neg (Ne.symm hki), mul_zero, zero_mul]
  · intro h
    exact absurd hi h

/-- The labels below `p` are the prime powers below `p`. -/
theorem sum_labels (g : ℕ → ℝ) (p : ℕ) :
    ∑ i ∈ primePowerLabels p, g (toothNumber i) = ∑ n ∈ Finset.range p, if IsPrimePow n then g n else 0 := by
  classical
  have hinj : Set.InjOn toothNumber (primePowerLabels p : Set (ℕ × ℕ)) := by
    intro i hi k hk h
    obtain ⟨hiP, hia, -⟩ := mem_labels hi
    obtain ⟨hkP, hka, -⟩ := mem_labels hk
    exact congrArg Subtype.val
      (toothNumber_injective (a₁ := ⟨i, hiP, hia⟩) (a₂ := ⟨k, hkP, hka⟩) h)
  rw [← Finset.sum_image hinj, ← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hiP, hia, hlt⟩ := mem_labels hi
    exact ⟨hlt, (isPrimePow_nat_iff _).2 ⟨i.1, i.2, hiP, hia, rfl⟩⟩
  · rintro ⟨hlt, hpp⟩
    obtain ⟨q, a, hq, ha, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    refine ⟨(q, a), ?_, rfl⟩
    unfold primePowerLabels
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have h1 : q ≤ q ^ a := Nat.le_self_pow (by omega) _
    have h2 : a < q ^ a := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hq.two_le _)
    exact ⟨⟨by omega, by omega⟩, hq, ha, hlt⟩

/-- **The networks' twisted `V`-trace Gram tends to the diagonal prime packing** (`twistedTraceGram_tendsto_fullPrime`, on
the networks): `Σ_{m,n < p} 12/(p − 1) Tr V_m V_n · cos(γ (log m − log n)) ⟨v_m, v_n⟩ → Σ_{n prime power} ‖e(n)‖²`. -/
theorem twistedTraceGram_tendsto (e : ℕ → E) (he : Summable fun n : ℕ => (n : ℝ) * ‖e n‖) (γ : ℕ → ℝ) :
    Tendsto (fun j => ∑ i ∈ primePowerLabels (level 0 j), ∑ k ∈ primePowerLabels (level 0 j),
      (12 / (((level 0 j : ℕ) : ℝ) - 1) * (vMat j i * vMat j k).trace) *
        (twistKernel (γ j) i k * ⟪normEdge e i, normEdge e k⟫)) atTop
      (𝓝 (∑' n : ℕ, if IsPrimePow n then ‖e n‖ ^ 2 else 0)) := by
  classical
  -- the diagonal packing is summable and its partial sums converge
  have hg : Summable fun n : ℕ => if IsPrimePow n then ‖e n‖ ^ 2 else 0 := by
    refine Summable.of_norm_bounded_eventually_nat he ?_
    have hsmall := (he.tendsto_atTop_zero).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have ha0 : 0 ≤ (n : ℝ) * ‖e n‖ := by positivity
    have hle : ‖e n‖ ≤ (n : ℝ) * ‖e n‖ := le_mul_of_one_le_left (norm_nonneg _) hn1'
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg (e n)]
    · rw [norm_zero]; exact ha0
  have hdiag : Tendsto (fun j => ∑ i ∈ primePowerLabels (level 0 j), ‖e (toothNumber i)‖ ^ 2) atTop
      (𝓝 (∑' n : ℕ, if IsPrimePow n then ‖e n‖ ^ 2 else 0)) := by
    have h := (hg.hasSum.tendsto_sum_nat).comp (level_tendsto 0)
    refine h.congr fun j => ?_
    simp only [Function.comp_apply]
    exact (sum_labels (fun n => ‖e n‖ ^ 2) (level 0 j)).symm
  have h := (twistedNetError_tendsto e he γ).add hdiag
  rw [zero_add] at h
  refine h.congr fun j => ?_
  rw [← mass_gram e (γ j) (primePowerLabels (level 0 j)) (fun i hi => (mem_labels hi).1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold netError
  ring

end RH.SerreLaw

#print axioms RH.SerreLaw.tendsto_moving_double_sum_zero
#print axioms RH.SerreLaw.netError_tendsto
#print axioms RH.SerreLaw.abs_netError_le
#print axioms RH.SerreLaw.twistedNetError_tendsto
#print axioms RH.SerreLaw.twistedTraceGram_tendsto
