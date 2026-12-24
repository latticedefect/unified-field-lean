/-
Module 99: 4D Hypercubic 1-Variable Coupled-Purity Doubling Theorem (`R24-A1a`, `R24-A1b`),
Concrete PSD Matrix Instance, and Uniform 4D Spectral-Gap Capstone (`YMCentre.IR.CoupledPurityDoubling4D`).
Scope: `clay_complete = false`; `0` Clay seams closed; 0/0 pure-Mathlib standalone closure (Lean 4.33.1). -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
noncomputable section
namespace YMCentre.IR.CoupledPurityDoubling4D
-- Part 1: Positive trace-class spectrum, Theorem R24-A1a, and finite-dimensional PSD matrix constructor
structure PosSpectrum where
  lam : ℕ → ℝ
  lam_nonneg : ∀ i, 0 ≤ lam i
  lam_antitone : Antitone lam
  lam0_pos : 0 < lam 0
  summable_lam : Summable lam
def PosSpectrum.Z (s : PosSpectrum) (L : ℕ) : ℝ := ∑' i, s.lam i ^ L
def PosSpectrum.purity (s : PosSpectrum) (L : ℕ) : ℝ := s.Z (2 * L) / s.Z L ^ 2
lemma PosSpectrum.summable_pow (s : PosSpectrum) {L : ℕ} (hL : 1 ≤ L) : Summable (fun i => s.lam i ^ L) := Summable.of_nonneg_of_le (fun i => pow_nonneg (s.lam_nonneg i) L) (fun i => by rw [← Nat.sub_add_cancel hL, pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.lam_nonneg i) (s.lam_antitone (Nat.zero_le i)) _) (s.lam_nonneg i)) (s.summable_lam.mul_left (s.lam 0 ^ (L - 1)))
lemma PosSpectrum.Z_pos (s : PosSpectrum) {L : ℕ} (hL : 1 ≤ L) : 0 < s.Z L := lt_of_lt_of_le (pow_pos s.lam0_pos L) ((s.summable_pow hL).le_tsum 0 fun i _ => pow_nonneg (s.lam_nonneg i) L)
lemma PosSpectrum.purity_pos (s : PosSpectrum) {L : ℕ} (hL : 1 ≤ L) : 0 < s.purity L := div_pos (s.Z_pos (by omega)) (pow_pos (s.Z_pos hL) 2)
theorem PosSpectrum.Z_le_Z_rpow (s : PosSpectrum) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) : s.Z q ≤ s.Z p ^ ((q : ℝ) / (p : ℝ)) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega); have hr : (1 : ℝ) ≤ (q : ℝ) / (p : ℝ) := (one_le_div hpR).mpr (Nat.cast_le.mpr hpq); have ha : 0 < s.Z p := s.Z_pos hp
  have hle : ∀ i, s.lam i ^ q ≤ (s.Z p ^ ((q : ℝ) / (p : ℝ)) / s.Z p) * s.lam i ^ p := fun i => by
    have hi : s.lam i ^ p ≤ s.Z p := (s.summable_pow hp).le_tsum i fun j _ => pow_nonneg (s.lam_nonneg j) p; have hw0 : 0 ≤ s.lam i ^ p / s.Z p := div_nonneg (pow_nonneg (s.lam_nonneg i) p) ha.le
    have hpow : (s.lam i ^ p / s.Z p) ^ ((q : ℝ) / (p : ℝ)) ≤ s.lam i ^ p / s.Z p := (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hw0 ((div_le_one ha).mpr hi) zero_le_one hr)
    have hpow' : s.lam i ^ q / s.Z p ^ ((q : ℝ) / (p : ℝ)) ≤ s.lam i ^ p / s.Z p := (by rwa [Real.div_rpow (pow_nonneg (s.lam_nonneg i) p) ha.le, ← Real.rpow_natCast (s.lam i) p, ← Real.rpow_mul (s.lam_nonneg i), mul_div_cancel₀ _ hpR.ne', Real.rpow_natCast, Real.rpow_natCast] at hpow); have haR : 0 < s.Z p ^ ((q : ℝ) / (p : ℝ)) := Real.rpow_pos_of_pos ha ((q : ℝ) / (p : ℝ))
    have h := mul_le_mul_of_nonneg_left hpow' haR.le; rw [mul_div_cancel₀ _ haR.ne'] at h; linarith [show s.Z p ^ ((q : ℝ) / (p : ℝ)) * (s.lam i ^ p / s.Z p) = (s.Z p ^ ((q : ℝ) / (p : ℝ)) / s.Z p) * s.lam i ^ p by ring]
  exact ((s.summable_pow (by omega)).tsum_le_tsum hle ((s.summable_pow hp).mul_left _)).trans_eq (by rw [tsum_mul_left]; exact div_mul_cancel₀ _ ha.ne')
lemma PosSpectrum.purity_le_one (s : PosSpectrum) {L : ℕ} (hL : 1 ≤ L) : s.purity L ≤ 1 := by have h := s.Z_le_Z_rpow hL (by omega : L ≤ 2 * L); have h2 : ((2 * L : ℕ) : ℝ) / (L : ℝ) = ((2 : ℕ) : ℝ) := (by push_cast; exact mul_div_cancel_right₀ 2 (Nat.cast_ne_zero.mpr (by omega))); rw [h2, Real.rpow_natCast] at h; exact (div_le_one (pow_pos (s.Z_pos hL) 2)).mpr h
lemma PosSpectrum.finset_purity_sq_ineq {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) (S : Finset ℕ) : 2 * ((∑ i ∈ S, y i ^ 2) ^ 2 - ∑ i ∈ S, y i ^ 4) ≤ ((∑ i ∈ S, y i) ^ 2 - ∑ i ∈ S, y i ^ 2) ^ 2 := by
  have hOff (f : ℕ → ℝ) : ∑ p ∈ S.offDiag, f p.1 * f p.2 = (∑ i ∈ S, f i) ^ 2 - ∑ i ∈ S, f i ^ 2 := by
    have h : ∑ p ∈ S.diag, f p.1 * f p.2 + ∑ p ∈ S.offDiag, f p.1 * f p.2 = (∑ i ∈ S, f i) ^ 2 := (by rw [← Finset.sum_union (Finset.disjoint_diag_offDiag S), Finset.diag_union_offDiag, Finset.sum_product, ← Finset.sum_mul_sum, sq])
    rw [Finset.sum_diag] at h; have hd : ∑ i ∈ S, f i * f i = ∑ i ∈ S, f i ^ 2 := Finset.sum_congr rfl fun _ _ => (sq _).symm; linarith
  have hg : ∀ p : ℕ × ℕ, 0 ≤ y p.1 * y p.2 := fun p => mul_nonneg (hy p.1) (hy p.2)
  have hterm : ∀ p ∈ S.offDiag, 2 * (y p.1 * y p.2) ^ 2 ≤ ∑ q ∈ S.offDiag, (y p.1 * y p.2) * (y q.1 * y q.2) := fun p hp => by
    have hne : p ≠ (p.2, p.1) := fun h => (Finset.mem_offDiag.mp hp).2.2 (congrArg Prod.fst h); have hsw : (p.2, p.1) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨(Finset.mem_offDiag.mp hp).2.1, (Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.2.symm⟩
    exact (by rw [Finset.sum_pair hne]; ring : 2 * (y p.1 * y p.2) ^ 2 = ∑ q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)), (y p.1 * y p.2) * (y q.1 * y q.2)).trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hsw)) fun q _ _ => mul_nonneg (hg p) (hg q))
  have hsq : ∑ p ∈ S.offDiag, (y p.1 * y p.2) ^ 2 = (∑ i ∈ S, y i ^ 2) ^ 2 - ∑ i ∈ S, y i ^ 4 := (by rw [show (∑ p ∈ S.offDiag, (y p.1 * y p.2) ^ 2) = ∑ p ∈ S.offDiag, y p.1 ^ 2 * y p.2 ^ 2 from Finset.sum_congr rfl fun _ _ => by ring, hOff (fun i => y i ^ 2), show (∑ i ∈ S, (y i ^ 2) ^ 2) = ∑ i ∈ S, y i ^ 4 from Finset.sum_congr rfl fun _ _ => by ring])
  exact (by rw [← hsq, Finset.mul_sum] : 2 * ((∑ i ∈ S, y i ^ 2) ^ 2 - ∑ i ∈ S, y i ^ 4) = ∑ p ∈ S.offDiag, 2 * (y p.1 * y p.2) ^ 2).trans_le ((Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.sum_mul_sum, ← sq, hOff y]))
theorem PosSpectrum.one_sub_purity_doubling_le (s : PosSpectrum) {L : ℕ} (hL : 1 ≤ L) : 1 - s.purity (2 * L) ≤ (1 - s.purity L) ^ 2 / (2 * s.purity L ^ 2) := by
  let y : ℕ → ℝ := fun i => s.lam i ^ L; have hy2 : ∀ i, y i ^ 2 = s.lam i ^ (2 * L) := fun i => (by dsimp [y]; rw [← pow_mul, mul_comm]); have hy4 : ∀ i, y i ^ 4 = s.lam i ^ (4 * L) := fun i => (by dsimp [y]; rw [← pow_mul, mul_comm])
  have h1 := (s.summable_pow hL).hasSum.tendsto_sum_nat; have h2 := (s.summable_pow (by omega : 1 ≤ 2 * L)).hasSum.tendsto_sum_nat; have h4 := (s.summable_pow (by omega : 1 ≤ 4 * L)).hasSum.tendsto_sum_nat
  have hlim : 2 * (s.Z (2 * L) ^ 2 - s.Z (4 * L)) ≤ (s.Z L ^ 2 - s.Z (2 * L)) ^ 2 := le_of_tendsto_of_tendsto (((h2.pow 2).sub h4).const_mul 2) (((h1.pow 2).sub h2).pow 2) (Filter.Eventually.of_forall fun n => by simpa [y, hy2, hy4] using PosSpectrum.finset_purity_sq_ineq (fun i => pow_nonneg (s.lam_nonneg i) L) (Finset.range n))
  have hZ1 : 0 < s.Z L := s.Z_pos hL; have hZ2 : 0 < s.Z (2 * L) := s.Z_pos (by omega); simp only [PosSpectrum.purity, show 2 * (2 * L) = 4 * L by omega]; field_simp; linarith
theorem PosSpectrum.purity_doubling_two_thirds (s : PosSpectrum) {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv0 : 0 ≤ v) (hv8 : v ≤ 1 / 8) (hP : 1 - v ≤ s.purity L) : 1 - (2 / 3) * v ^ 2 ≤ s.purity (2 * L) := by have hp0 := s.purity_pos hL; have hp1 := s.purity_le_one hL; have hsq := s.one_sub_purity_doubling_le hL; rw [le_div_iff₀ (show 0 < 2 * s.purity L ^ 2 by positivity)] at hsq; nlinarith
theorem PosSpectrum.ratio_pow_le_of_purity (s : PosSpectrum) {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu : u < 1 / 2) (hP : 1 - u ≤ s.purity L) : (s.lam 1 / s.lam 0) ^ L ≤ u / (1 - u) := by
  have hZ1 : 0 < s.Z L := s.Z_pos hL; have hy0 : 0 < s.lam 0 ^ L := pow_pos s.lam0_pos L; have hZ2_le : s.Z (2 * L) ≤ s.lam 0 ^ L * s.Z L := ((s.summable_pow (by omega)).tsum_le_tsum (fun i => by rw [two_mul, pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.lam_nonneg i) (s.lam_antitone (Nat.zero_le i)) L) (pow_nonneg (s.lam_nonneg i) L)) ((s.summable_pow hL).mul_left _)).trans_eq tsum_mul_left
  have h01 : s.lam 0 ^ L + s.lam 1 ^ L ≤ s.Z L := (by simpa [PosSpectrum.Z, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using (s.summable_pow hL).sum_le_tsum ({0, 1} : Finset ℕ) fun i _ => pow_nonneg (s.lam_nonneg i) L); have hmul : (1 - u) * s.Z L ^ 2 ≤ s.Z (2 * L) := (le_div_iff₀ (pow_pos hZ1 2)).mp hP; have h1 : (1 - u) * s.Z L ≤ s.lam 0 ^ L := (by nlinarith); rw [div_pow, div_le_div_iff₀ hy0 (by linarith : 0 < 1 - u)]; nlinarith
theorem PosSpectrum.lam1_lt_lam0_of_purity (s : PosSpectrum) {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu : u < 1 / 2) (hP : 1 - u ≤ s.purity L) : s.lam 1 < s.lam 0 := by have hr : (s.lam 1 / s.lam 0) ^ L < 1 := (s.ratio_pow_le_of_purity hL hu hP).trans_lt ((div_lt_one (by linarith)).mpr (by linarith)); exact (div_lt_one s.lam0_pos).mp (by by_contra h; push Not at h; exact hr.not_ge (one_le_pow₀ h))
def PosSpectrum.ofPosSemidefMatrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.PosSemidef) (htr : 0 < A.trace) : PosSpectrum where
  lam i := if h : i < Fintype.card n then hA.1.eigenvalues₀ ⟨i, h⟩ else 0
  lam_nonneg i := by split_ifs with h <;> [exact (by let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)); simpa [Matrix.IsHermitian.eigenvalues, e] using hA.eigenvalues_nonneg (e ⟨i, h⟩)); exact le_rfl]
  lam_antitone i j hij := by
    dsimp only; by_cases hj : j < Fintype.card n
    · have hi : i < Fintype.card n := lt_of_le_of_lt hij hj; rw [dif_pos hj, dif_pos hi]; exact hA.1.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)
    · rw [dif_neg hj]; by_cases hi : i < Fintype.card n
      · rw [dif_pos hi]; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)); simpa [Matrix.IsHermitian.eigenvalues, e] using hA.eigenvalues_nonneg (e ⟨i, hi⟩)
      · rw [dif_neg hi]
  lam0_pos := by have hex : ∃ i : n, 0 < hA.1.eigenvalues i := (by by_contra h; push Not at h; exact (Finset.sum_nonpos fun i _ => h i).not_gt (by simpa [hA.1.trace_eq_sum_eigenvalues] using htr)); obtain ⟨i, hi⟩ := hex; let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i; rw [dif_pos (Nat.zero_lt_of_lt k.2)]; exact lt_of_lt_of_le hi (hA.1.eigenvalues₀_antitone (show (⟨0, Nat.zero_lt_of_lt k.2⟩ : Fin (Fintype.card n)) ≤ k from Nat.zero_le k.1))
  summable_lam := summable_of_ne_finset_zero (s := Finset.range (Fintype.card n)) fun i hi => dif_neg (by simpa [Finset.mem_range] using hi)
theorem PosSpectrum.Z_ofPosSemidefMatrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.PosSemidef) (htr : 0 < A.trace) {L : ℕ} (hL : 1 ≤ L) : (PosSpectrum.ofPosSemidefMatrix A hA htr).Z L = (A ^ L).trace := by
  let m := Fintype.card n; let e := Fintype.equivOfCardEq (Fintype.card_fin m)
  have h1 : (PosSpectrum.ofPosSemidefMatrix A hA htr).Z L = ∑ i ∈ Finset.range m, (if h : i < m then hA.1.eigenvalues₀ ⟨i, h⟩ else 0) ^ L := (by unfold PosSpectrum.Z PosSpectrum.ofPosSemidefMatrix; exact tsum_eq_sum fun i hi => by dsimp only; rw [dif_neg (by simpa [Finset.mem_range] using hi), zero_pow (by omega)])
  have h2 : ∑ i ∈ Finset.range m, (if h : i < m then hA.1.eigenvalues₀ ⟨i, h⟩ else 0) ^ L = ∑ k : Fin m, hA.1.eigenvalues₀ k ^ L := (by rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ => by rw [dif_pos k.2]); have h3 : ∑ k : Fin m, hA.1.eigenvalues₀ k ^ L = ∑ i : n, hA.1.eigenvalues i ^ L := (Equiv.sum_comp e.symm fun k => hA.1.eigenvalues₀ k ^ L).symm
  have h4 : (A ^ L).trace = ∑ i : n, hA.1.eigenvalues i ^ L := (by conv_lhs => rw [hA.1.spectral_theorem, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]; simp [RCLike.ofReal_real_eq_id]); rw [h1, h2, h3, h4]
-- Part 2: Dimension-generic symmetric positive-transfer boxes, Theorem R24-A1b, and 4D uniform spectral gap
structure CoupledBoxData (d : ℕ) where
  Z : (Fin (d + 1) → ℕ) → ℝ
  symm : ∀ (σ : Equiv.Perm (Fin (d + 1))) (L : Fin (d + 1) → ℕ), (∀ i, 2 ≤ L i) → Z (L ∘ σ) = Z L
  spec : ∀ (L : Fin d → ℕ), (∀ i, 2 ≤ L i) → ∃ s : PosSpectrum, ∀ n, 2 ≤ n → Z (Fin.snoc L n) = s.Z n
def CoupledBoxData.purityLast {d : ℕ} (B : CoupledBoxData d) (L : Fin d → ℕ) (m : ℕ) : ℝ := B.Z (Fin.snoc L (2 * m)) / B.Z (Fin.snoc L m) ^ 2
def CoupledBoxData.fixFirst {d : ℕ} (B : CoupledBoxData (d + 1)) (L₀ : ℕ) (hL₀ : 2 ≤ L₀) : CoupledBoxData d where
  Z L := B.Z (Fin.cons L₀ L)
  symm σ L hL := by let e : Equiv.Perm (Fin (d + 2)) := ⟨Fin.cases 0 (fun i => (σ i).succ), Fin.cases 0 (fun i => (σ.symm i).succ), fun i => Fin.cases rfl (fun _ => by simp) i, fun i => Fin.cases rfl (fun _ => by simp) i⟩; rw [show Fin.cons L₀ (L ∘ σ) = Fin.cons L₀ L ∘ e from funext fun i => Fin.cases rfl (fun _ => rfl) i]; exact B.symm e _ (Fin.cases hL₀ hL)
  spec L hL := by obtain ⟨s, hs⟩ := B.spec (Fin.cons L₀ L) (Fin.cases hL₀ hL); exact ⟨s, fun n hn => by rw [Fin.cons_snoc_eq_snoc_cons]; exact hs n hn⟩
lemma CoupledBoxData.spec_update {d : ℕ} (B : CoupledBoxData d) (X : Fin (d + 1) → ℕ) (hX : ∀ i, 2 ≤ X i) (μ : Fin (d + 1)) : ∃ s : PosSpectrum, ∀ n, 2 ≤ n → B.Z (Function.update X μ n) = s.Z n := by
  let σ := Equiv.swap μ (Fin.last d); obtain ⟨s, hs⟩ := B.spec (Fin.init (X ∘ σ)) fun i => hX (σ i.castSucc); refine ⟨s, fun n hn => ?_⟩
  have hEq : Function.update X μ n ∘ σ = Fin.snoc (Fin.init (X ∘ σ)) n := funext fun i => Fin.lastCases (by simp [σ, Function.update]) (fun j => by have hne : σ j.castSucc ≠ μ := fun h => Fin.castSucc_ne_last j (σ.injective (h.trans (Equiv.swap_apply_right μ (Fin.last d)).symm)); simp [σ, Fin.snoc_castSucc, Fin.init, Function.update, hne]) i
  rw [← B.symm σ _ fun i => by by_cases h : i = μ <;> simp [h, hn, hX], hEq]; exact hs n hn
lemma CoupledBoxData.Z_pos {d : ℕ} (B : CoupledBoxData d) (X : Fin (d + 1) → ℕ) (hX : ∀ i, 2 ≤ X i) : 0 < B.Z X := by obtain ⟨s, hs⟩ := B.spec_update X hX 0; have h1 := hs (X 0) (hX 0); rw [Function.update_eq_self] at h1; rw [h1]; exact s.Z_pos (by have := hX 0; omega)
lemma CoupledBoxData.cross_axis_purity_ge {d : ℕ} (B : CoupledBoxData d) (X : Fin (d + 1) → ℕ) (hX : ∀ i, 2 ≤ X i) (μ ν : Fin (d + 1)) :
    (B.Z (Function.update (Function.update X μ (2 * X μ)) ν (2 * X ν)) / B.Z (Function.update X ν (2 * X ν)) ^ 2) * (B.Z (Function.update X ν (2 * X ν)) / B.Z X ^ 2) ^ 2 ≤ B.Z (Function.update (Function.update X μ (2 * X μ)) ν (2 * X ν)) / B.Z (Function.update X μ (2 * X μ)) ^ 2 := by
  obtain ⟨s, hs⟩ := B.spec_update X hX μ; have hμ := hX μ; have hν := hX ν; have hp1 : B.Z (Function.update X μ (2 * X μ)) / B.Z X ^ 2 ≤ 1 := (by have h1 := hs (X μ) hμ; rw [Function.update_eq_self] at h1; rw [hs (2 * X μ) (by omega), h1]; exact s.purity_le_one (by omega))
  have hZX : 0 < B.Z X := B.Z_pos X hX; have hZμ : 0 < B.Z (Function.update X μ (2 * X μ)) := B.Z_pos _ fun i => by by_cases h : i = μ <;> simp [h, hX]; omega
  have hZν : 0 < B.Z (Function.update X ν (2 * X ν)) := B.Z_pos _ (fun i => by by_cases h : i = ν <;> simp [h, hX]; omega); have hZμν : 0 < B.Z (Function.update (Function.update X μ (2 * X μ)) ν (2 * X ν)) := B.Z_pos _ fun i => if h1 : i = ν then (by subst h1; simp; omega) else if h2 : i = μ then (by subst h2; simp [h1]; omega) else (by simp [h1, h2, hX])
  have hsq : B.Z (Function.update X μ (2 * X μ)) ^ 2 ≤ (B.Z X ^ 2) ^ 2 := pow_le_pow_left₀ hZμ.le ((div_le_one (pow_pos hZX 2)).mp hp1) 2; rw [show (B.Z (Function.update (Function.update X μ (2 * X μ)) ν (2 * X ν)) / B.Z (Function.update X ν (2 * X ν)) ^ 2) * (B.Z (Function.update X ν (2 * X ν)) / B.Z X ^ 2) ^ 2 = B.Z (Function.update (Function.update X μ (2 * X μ)) ν (2 * X ν)) / (B.Z X ^ 2) ^ 2 by field_simp]; exact div_le_div_of_nonneg_left hZμν.le (pow_pos hZμ 2) hsq
def stepBox {d : ℕ} (m k : ℕ) : Fin (d + 1) → ℕ := fun i => if (i : ℕ) < k then 2 * m else m
def padWith2m {d s : ℕ} (Ls : Fin s → ℕ) (M : ℕ) : Fin d → ℕ := fun i => if h : (i : ℕ) < s then Ls ⟨i, h⟩ else M
theorem CoupledBoxData.hypercubic_step {d : ℕ} (hd : d ≤ 3) (B : CoupledBoxData d) {L : ℕ} (hL : 2 ≤ L) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80) (hinit : 1 - u ≤ B.purityLast (fun _ => 2 * L) L) :
    ∀ k : Fin (d + 1), 1 - (2 / 3) * (4 : ℝ) ^ (k : ℕ) * u ^ 2 ≤ B.Z (stepBox (2 * L) (k.1 + 1)) / B.Z (stepBox (2 * L) k.1) ^ 2 := by
  let halfBox (k : ℕ) : Fin (d + 1) → ℕ := fun i => if (i : ℕ) < k then 4 * L else if (i : ℕ) = k then L else 2 * L; have hhalf_ge : ∀ k i, 2 ≤ halfBox k i := fun k i => by dsimp [halfBox]; split_ifs <;> omega
  have hsq_step : ∀ (k : Fin (d + 1)), 1 - (2 : ℝ) ^ k.1 * u ≤ B.Z (stepBox (2 * L) k.1) / B.Z (halfBox k.1) ^ 2 → 1 - (2 / 3) * ((2 : ℝ) ^ k.1 * u) ^ 2 ≤ B.Z (stepBox (2 * L) (k.1 + 1)) / B.Z (stepBox (2 * L) k.1) ^ 2 := fun k hak => by
    obtain ⟨s, hs⟩ := B.spec_update (halfBox k.1) (hhalf_ge k.1) k; have hu1 : Function.update (halfBox k.1) k L = halfBox k.1 := funext fun i => by by_cases h : i = k <;> simp [h, halfBox]
    have hu2 : Function.update (halfBox k.1) k (2 * L) = stepBox (2 * L) k.1 := funext fun i => if h : i = k then (by subst h; simp [stepBox]) else (by have hne : (i : ℕ) ≠ k.1 := fun e => h (Fin.ext e); simp [h, halfBox, stepBox, hne]; split_ifs <;> omega)
    have hu4 : Function.update (halfBox k.1) k (4 * L) = stepBox (2 * L) (k.1 + 1) := funext fun i => if h : i = k then (by subst h; simp [stepBox]; omega) else (by have hne : (i : ℕ) ≠ k.1 := fun e => h (Fin.ext e); simp [h, halfBox, stepBox, hne]; split_ifs <;> omega)
    have h2k : (2 : ℝ) ^ k.1 ≤ 8 := (pow_le_pow_right₀ (by norm_num) (by omega : k.1 ≤ 3)).trans (by norm_num); have hp : 1 - (2 : ℝ) ^ k.1 * u ≤ s.purity L := (by simpa [PosSpectrum.purity, ← hs L hL, ← hs (2 * L) (by omega), hu1, hu2] using hak)
    simpa [PosSpectrum.purity, ← hs (2 * L) (by omega), ← hs (4 * L) (by omega), hu2, hu4, show 2 * (2 * L) = 4 * L by omega] using s.purity_doubling_two_thirds (by omega) (by positivity) (by nlinarith) hp
  have ha : ∀ k, k ≤ d → 1 - (2 : ℝ) ^ k * u ≤ B.Z (stepBox (2 * L) k) / B.Z (halfBox k) ^ 2 := by
    intro k; induction k with
    | zero =>
      intro _; have hs0 : stepBox (d := d) (2 * L) 0 = Fin.snoc (fun _ : Fin d => 2 * L) (2 * L) := funext fun i => Fin.lastCases (by simp [stepBox]) (fun _ => by simp [stepBox]) i
      have hh0 : halfBox 0 = Fin.snoc (fun _ : Fin d => 2 * L) L ∘ Equiv.swap 0 (Fin.last d) := funext fun i =>
        if h0 : i = 0 then (by subst h0; simp [halfBox, Equiv.swap_apply_left])
        else if hl : i = Fin.last d then (by subst hl; have hd0 : d ≠ 0 := fun e => h0 (Fin.ext (by simp [e])); dsimp only [halfBox, Function.comp_apply]; rw [Equiv.swap_apply_right, Fin.val_last, if_neg (Nat.not_lt_zero d), if_neg hd0, show (0 : Fin (d + 1)) = (⟨0, Nat.pos_of_ne_zero hd0⟩ : Fin d).castSucc from Fin.ext rfl, Fin.snoc_castSucc])
        else (by have hne : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h); have hlt : (i : ℕ) < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (fun h => hl (Fin.ext h)); dsimp only [halfBox, Function.comp_apply]; rw [Equiv.swap_apply_of_ne_of_ne h0 hl, if_neg (Nat.not_lt_zero _), if_neg hne, show i = (⟨i.1, hlt⟩ : Fin d).castSucc from Fin.ext rfl, Fin.snoc_castSucc])
      rw [hs0, hh0, B.symm _ _ fun i => Fin.lastCases (by simp; omega) (fun _ => by simp; omega) i]; simpa [CoupledBoxData.purityLast] using hinit
    | succ k ih =>
      intro hk1; have hak := ih (by omega); let μ : Fin (d + 1) := ⟨k, by omega⟩; let ν : Fin (d + 1) := ⟨k + 1, by omega⟩; have hqk := hsq_step μ hak; let X := halfBox k ∘ Equiv.swap μ ν
      have hXμv : X μ = 2 * L := (by simp [X, halfBox, μ, ν]); have hXνv : X ν = L := (by simp [X, halfBox, μ, ν])
      have hXμ : Function.update X μ (2 * X μ) = halfBox (k + 1) := funext fun i => by rw [hXμv]; exact if h1 : i = μ then (by subst h1; simp [halfBox, μ]; ring) else if h2 : i = ν then (by subst h2; simp [h1, X, halfBox, μ, ν]) else (by simp [h1, X, Equiv.swap_apply_of_ne_of_ne h1 h2, halfBox]; have h1' : (i : ℕ) ≠ k := fun e => h1 (Fin.ext e); have h2' : (i : ℕ) ≠ k + 1 := fun e => h2 (Fin.ext e); split_ifs <;> omega)
      have hXν : Function.update X ν (2 * X ν) = stepBox (2 * L) k := funext fun i => by rw [hXνv]; exact if h2 : i = ν then (by subst h2; simp [stepBox, ν]) else if h1 : i = μ then (by subst h1; simp [h2, X, halfBox, stepBox, μ, ν]) else (by simp [h2, X, Equiv.swap_apply_of_ne_of_ne h1 h2, halfBox, stepBox]; have h1' : (i : ℕ) ≠ k := fun e => h1 (Fin.ext e); split_ifs <;> omega)
      have hXμν : Function.update (Function.update X μ (2 * X μ)) ν (2 * X ν) = stepBox (2 * L) (k + 1) := by rw [hXμ, hXνv]; exact funext fun i => if h2 : i = ν then (by subst h2; simp [stepBox, ν]) else (by have h2' : (i : ℕ) ≠ k + 1 := fun e => h2 (Fin.ext e); simp [h2, halfBox, stepBox, h2']; split_ifs <;> omega)
      have hcross := B.cross_axis_purity_ge X (fun _ => hhalf_ge k _) μ ν; rw [hXμν, hXμ, hXν, B.symm (Equiv.swap μ ν) (halfBox k) (hhalf_ge k)] at hcross
      set v := (2 : ℝ) ^ k * u; have hv0 : 0 ≤ v := (by positivity); have hv1 : v ≤ 1 / 8 := (by have : (2 : ℝ) ^ k ≤ 4 := (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 2)).trans (by norm_num); dsimp [v]; nlinarith)
      have hpoly : 1 - (2 : ℝ) ^ (k + 1) * u ≤ (1 - (2 / 3) * v ^ 2) * (1 - v) ^ 2 := (by rw [show (2 : ℝ) ^ (k + 1) * u = 2 * v by dsimp [v]; ring]; nlinarith [mul_nonneg (div_nonneg (sq_nonneg v) (by norm_num : (0 : ℝ) ≤ 3)) (by nlinarith : 0 ≤ 1 + 4 * v - 2 * v ^ 2)])
      exact hpoly.trans ((mul_le_mul hqk (pow_le_pow_left₀ (by linarith) hak 2) (sq_nonneg _) (le_trans (by nlinarith) hqk)).trans hcross)
  intro k; have hres := hsq_step k (ha k.1 (Nat.le_of_lt_succ k.2)); have h4 : ((2 : ℝ) ^ k.1 * u) ^ 2 = (4 : ℝ) ^ k.1 * u ^ 2 := (by rw [mul_pow, ← pow_mul, mul_comm k.1 2, pow_mul]; norm_num); simpa [h4, mul_assoc] using hres
theorem CoupledBoxData.dimension_drop {d : ℕ} (hd : d ≤ 3) (B : CoupledBoxData d) {L : ℕ} (hL : 2 ≤ L) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80) (hinit : 1 - u ≤ B.purityLast (fun _ => 2 * L) L) {s : ℕ} (hs : s ≤ d) (Ls : Fin s → ℕ) (hLs : ∀ i, 2 * L ≤ Ls i ∧ Ls i ≤ 4 * L) :
    1 - 80 * u ^ 2 ≤ B.purityLast (padWith2m Ls (4 * L)) (2 * L) := by
  let m := 2 * L; have hm : 2 ≤ m := (by omega); have hq := B.hypercubic_step hd hL hu0 hu hinit; have hZs : ∀ k, 0 < B.Z (stepBox m k) := fun k => B.Z_pos _ fun _ => by dsimp [stepBox]; split_ifs <;> omega
  let numBox (j : ℕ) : Fin (d + 1) → ℕ := fun i => if h : (i : ℕ) < s ∧ (i : ℕ) < j then Ls ⟨i, h.1⟩ else 2 * m
  let denBox (j : ℕ) : Fin (d + 1) → ℕ := fun i => if h : (i : ℕ) < s ∧ (i : ℕ) < j then Ls ⟨i, h.1⟩ else if (i : ℕ) < s then m else if (i : ℕ) < d then 2 * m else m
  let θ (j : ℕ) : ℝ := ∏ k ∈ Finset.range j, if h : k < s then (Ls ⟨k, h⟩ : ℝ) / (2 * m : ℝ) else 1
  have hθ1 : θ s ≤ 1 := Finset.prod_le_one (fun k _ => by split_ifs <;> positivity) fun k hk => by have hks := Finset.mem_range.mp hk; rw [dif_pos hks]; exact (div_le_one (by positivity)).mpr (by exact_mod_cast (show Ls ⟨k, hks⟩ ≤ 2 * m by have := (hLs ⟨k, hks⟩).2; omega))
  have hnum_ge : ∀ j i, 2 ≤ numBox j i := fun j i => by dsimp [numBox]; split_ifs with h <;> [exact le_trans (by omega) (hLs _).1; omega]
  have hden_ge : ∀ j i, 2 ≤ denBox j i := fun j i => by dsimp [denBox]; split_ifs with h <;> [exact le_trans (by omega) (hLs _).1; omega; omega; omega]
  have hnum : ∀ j ≤ s, B.Z (stepBox m (d + 1)) ^ θ j ≤ B.Z (numBox j) := by
    intro j; induction j with
    | zero => intro _; have h0 : numBox 0 = stepBox m (d + 1) := funext fun i => (by simp [numBox, stepBox, i.2]); simp [θ, h0]
    | succ j ih =>
      intro hj; have hjs : j < s := (by omega); let μ : Fin (d + 1) := ⟨j, by omega⟩; obtain ⟨sp, hsp⟩ := B.spec_update (numBox (j + 1)) (hnum_ge (j + 1)) μ
      have hu1 : Function.update (numBox (j + 1)) μ (Ls ⟨j, hjs⟩) = numBox (j + 1) := funext fun i => if h : i = μ then (by subst h; dsimp only [Function.update, numBox, μ]; rw [dif_pos rfl, dif_pos ⟨hjs, Nat.lt_succ_self j⟩]) else (by simp [h])
      have hu2 : Function.update (numBox (j + 1)) μ (2 * m) = numBox j := funext fun i => if h : i = μ then (by subst h; dsimp only [Function.update, numBox, μ]; rw [dif_pos rfl, dif_neg (by omega)]) else (by have hne : (i : ℕ) ≠ j := fun e => h (Fin.ext e); dsimp only [Function.update, numBox]; rw [dif_neg h]; exact if hi : (i : ℕ) < s ∧ (i : ℕ) < j then (by rw [dif_pos ⟨hi.1, by omega⟩, dif_pos hi]) else (by rw [dif_neg (by omega), dif_neg hi]))
      have hLr := hLs ⟨j, hjs⟩; have hLpos : (0 : ℝ) < Ls ⟨j, hjs⟩ := Nat.cast_pos.mpr (by omega); have hrat : (0 : ℝ) < (Ls ⟨j, hjs⟩ : ℝ) / (2 * m : ℝ) := div_pos hLpos (by positivity)
      have hstep : B.Z (numBox j) ≤ B.Z (numBox (j + 1)) ^ ((2 * m : ℝ) / (Ls ⟨j, hjs⟩ : ℝ)) := (by rw [← hu2, hsp (2 * m) (by omega), ← hu1, hsp (Ls ⟨j, hjs⟩) (by omega)]; simpa [show ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) by push_cast; ring] using sp.Z_le_Z_rpow (by omega : 1 ≤ Ls ⟨j, hjs⟩) (by omega : Ls ⟨j, hjs⟩ ≤ 2 * m))
      have hstep' : B.Z (numBox j) ^ ((Ls ⟨j, hjs⟩ : ℝ) / (2 * m : ℝ)) ≤ B.Z (numBox (j + 1)) := (Real.rpow_le_rpow (B.Z_pos _ (hnum_ge j)).le hstep hrat.le).trans_eq (by rw [← Real.rpow_mul (B.Z_pos _ (hnum_ge (j + 1))).le, show (2 * (m : ℝ) / (Ls ⟨j, hjs⟩ : ℝ)) * ((Ls ⟨j, hjs⟩ : ℝ) / (2 * (m : ℝ))) = 1 by field_simp, Real.rpow_one])
      rw [show θ (j + 1) = θ j * ((Ls ⟨j, hjs⟩ : ℝ) / (2 * m : ℝ)) by simp [θ, Finset.prod_range_succ, dif_pos hjs], Real.rpow_mul (hZs _).le]; exact (Real.rpow_le_rpow (Real.rpow_nonneg (hZs _).le _) (ih (by omega)) hrat.le).trans hstep'
  have hden : ∀ j ≤ s, B.Z (denBox j) ≤ B.Z (stepBox m (d - s)) ^ ((2 : ℝ) ^ j * θ j) := by
    intro j; induction j with
    | zero => intro _; let f1 : Fin (d + 1) → Fin (d + 1) := fun i => if h1 : i.1 < d - s then ⟨i.1 + s, by omega⟩ else if h2 : i.1 < d then ⟨i.1 - (d - s), by omega⟩ else ⟨d, by omega⟩; let f2 : Fin (d + 1) → Fin (d + 1) := fun i => if h1 : i.1 < s then ⟨i.1 + (d - s), by omega⟩ else if h2 : i.1 < d then ⟨i.1 - s, by omega⟩ else ⟨d, by omega⟩; let σ : Equiv.Perm (Fin (d + 1)) := ⟨f1, f2, fun i => Fin.ext (by dsimp only [f1]; split_ifs <;> (dsimp only [f2]; split_ifs <;> (dsimp only; omega))), fun i => Fin.ext (by dsimp only [f2]; split_ifs <;> (dsimp only [f1]; split_ifs <;> (dsimp only; omega)))⟩; rw [← B.symm σ (denBox 0) (hden_ge 0), show denBox 0 ∘ σ = stepBox m (d - s) from funext fun i => by dsimp only [Function.comp_apply, σ, Equiv.coe_fn_mk, f1]; split_ifs <;> (dsimp only [denBox, stepBox]; split_ifs <;> omega)]; simp [θ]
    | succ j ih =>
      intro hj; have hjs : j < s := (by omega); let μ : Fin (d + 1) := ⟨j, by omega⟩; obtain ⟨sp, hsp⟩ := B.spec_update (denBox j) (hden_ge j) μ
      have hu1 : Function.update (denBox j) μ m = denBox j := funext fun i => if h : i = μ then (by subst h; dsimp only [Function.update, denBox, μ]; rw [dif_pos rfl, dif_neg (by omega), if_pos hjs]) else (by simp [h])
      have hu2 : Function.update (denBox j) μ (Ls ⟨j, hjs⟩) = denBox (j + 1) := funext fun i => if h : i = μ then (by subst h; dsimp only [Function.update, denBox, μ]; rw [dif_pos rfl, dif_pos ⟨hjs, Nat.lt_succ_self j⟩]) else (by have hne : (i : ℕ) ≠ j := fun e => h (Fin.ext e); dsimp only [Function.update, denBox]; rw [dif_neg h]; exact if hi : (i : ℕ) < s ∧ (i : ℕ) < j then (by rw [dif_pos hi, dif_pos ⟨hi.1, by omega⟩]) else (by rw [dif_neg hi, dif_neg (by omega)]))
      have hLr := hLs ⟨j, hjs⟩; have hstep : B.Z (denBox (j + 1)) ≤ B.Z (denBox j) ^ ((Ls ⟨j, hjs⟩ : ℝ) / (m : ℝ)) := (by rw [← hu2, hsp (Ls ⟨j, hjs⟩) (by omega), ← hu1, hsp m hm]; exact sp.Z_le_Z_rpow (by omega) hLr.1)
      have hθs : (2 : ℝ) ^ (j + 1) * θ (j + 1) = ((2 : ℝ) ^ j * θ j) * ((Ls ⟨j, hjs⟩ : ℝ) / (m : ℝ)) := (by have hrat : (Ls ⟨j, hjs⟩ : ℝ) / (m : ℝ) = 2 * ((Ls ⟨j, hjs⟩ : ℝ) / (2 * m : ℝ)) := (by field_simp); rw [pow_succ, hrat]; simp [θ, Finset.prod_range_succ, dif_pos hjs]; ring)
      exact hstep.trans ((Real.rpow_le_rpow (B.Z_pos _ (hden_ge j)).le (ih (by omega)) (by positivity)).trans_eq (by rw [← Real.rpow_mul (hZs _).le, hθs]))
  have htel : ∀ t, d - s + t ≤ d + 1 → B.Z (stepBox m (d - s + t)) / B.Z (stepBox m (d - s)) ^ (2 ^ t) = ∏ j ∈ Finset.range t, (B.Z (stepBox m (d - s + j + 1)) / B.Z (stepBox m (d - s + j)) ^ 2) ^ (2 ^ (t - 1 - j)) := by
    intro t; induction t with | zero => intro _; simp [div_self (hZs _).ne'] | succ t ih =>
      intro ht; have hZ := (hZs (d - s + t)).ne'; have hZ0 := (hZs (d - s)).ne'
      rw [show B.Z (stepBox m (d - s + (t + 1))) / B.Z (stepBox m (d - s)) ^ (2 ^ (t + 1)) = (B.Z (stepBox m (d - s + t + 1)) / B.Z (stepBox m (d - s + t)) ^ 2) * (B.Z (stepBox m (d - s + t)) / B.Z (stepBox m (d - s)) ^ (2 ^ t)) ^ 2 by rw [show d - s + (t + 1) = d - s + t + 1 by omega, pow_succ, pow_mul]; field_simp, ih (by omega), Finset.prod_range_succ, show t + 1 - 1 - t = 0 by omega, pow_zero, pow_one, mul_comm, ← Finset.prod_pow]
      congr 1; exact Finset.prod_congr rfl fun j hj => by rw [← pow_mul, ← pow_succ, show t - 1 - j + 1 = t + 1 - 1 - j by have := Finset.mem_range.mp hj; omega]
  have hXeq := htel (s + 1) (by omega); rw [show d - s + (s + 1) = d + 1 by omega] at hXeq; set X := B.Z (stepBox m (d + 1)) / B.Z (stepBox m (d - s)) ^ (2 ^ (s + 1)); have hXpos : 0 < X := div_pos (hZs _) (pow_pos (hZs _) _)
  have hXle1 : X ≤ 1 := by
    rw [hXeq]; refine Finset.prod_le_one (fun _ _ => pow_nonneg (div_nonneg (hZs _).le (sq_nonneg _)) _) fun j hj => pow_le_one₀ (div_nonneg (hZs _).le (sq_nonneg _)) ?_
    let μ : Fin (d + 1) := ⟨d - s + j, by have := Finset.mem_range.mp hj; omega⟩; obtain ⟨sp, hsp⟩ := B.spec_update (stepBox m (d - s + j)) (fun _ => by dsimp [stepBox]; split_ifs <;> omega) μ
    have hu1 : Function.update (stepBox m (d - s + j)) μ m = stepBox m (d - s + j) := funext fun i => if h : i = μ then (by subst h; simp [stepBox, μ]) else (by simp [h])
    have hu2 : Function.update (stepBox m (d - s + j)) μ (2 * m) = stepBox m (d - s + j + 1) := funext fun i => if h : i = μ then (by subst h; simp [stepBox, μ]) else (by have hne : (i : ℕ) ≠ d - s + j := fun e => h (Fin.ext e); simp [h, stepBox]; split_ifs <;> omega)
    simpa [PosSpectrum.purity, ← hsp m hm, ← hsp (2 * m) (by omega), hu1, hu2] using sp.purity_le_one (L := m) (by omega)
  have hns : numBox s = Fin.snoc (padWith2m Ls (4 * L)) (2 * (2 * L)) := funext fun i => Fin.lastCases (by dsimp only [numBox]; rw [Fin.snoc_last, dif_neg (by simp; omega)]) (fun j => by rw [Fin.snoc_castSucc]; dsimp only [numBox, padWith2m]; rw [Fin.val_castSucc]; exact if hj : j.1 < s then (by rw [dif_pos ⟨hj, hj⟩, dif_pos hj]) else (by rw [dif_neg (by omega), dif_neg hj]; dsimp [m]; ring)) i
  have hds : denBox s = Fin.snoc (padWith2m Ls (4 * L)) (2 * L) := funext fun i => Fin.lastCases (by dsimp only [denBox]; rw [Fin.snoc_last, dif_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp)]) (fun j => by rw [Fin.snoc_castSucc]; dsimp only [denBox, padWith2m]; rw [Fin.val_castSucc]; exact if hj : j.1 < s then (by rw [dif_pos ⟨hj, hj⟩, dif_pos hj]) else (by rw [dif_neg (by omega), if_neg hj, if_pos j.2, dif_neg hj]; dsimp [m]; ring)) i
  have hpur : X ^ θ s ≤ B.purityLast (padWith2m Ls (4 * L)) (2 * L) := by
    rw [CoupledBoxData.purityLast, ← hns, ← hds]; have hD2 : B.Z (denBox s) ^ 2 ≤ (B.Z (stepBox m (d - s)) ^ (2 ^ (s + 1))) ^ θ s := (pow_le_pow_left₀ (B.Z_pos _ (hden_ge s)).le (hden s le_rfl) 2).trans_eq (by rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (hZs _).le, ← Real.rpow_natCast (B.Z _), ← Real.rpow_mul (hZs _).le]; congr 1; push_cast; ring)
    rw [show X ^ θ s = B.Z (stepBox m (d + 1)) ^ θ s / (B.Z (stepBox m (d - s)) ^ (2 ^ (s + 1))) ^ θ s from Real.div_rpow (hZs _).le (pow_pos (hZs _) _).le _]; exact div_le_div₀ (B.Z_pos _ (hnum_ge s)).le (hnum s le_rfl) (pow_pos (B.Z_pos _ (hden_ge s)) 2) hD2
  have hXθ : X ≤ X ^ θ s := (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hXpos hXle1 hθ1)
  have hprod_ge : ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ j ∈ S, 0 ≤ c j ∧ c j ≤ 1) → 1 - ∑ j ∈ S, c j ≤ ∏ j ∈ S, (1 - c j) := fun S c hc => by induction S using Finset.induction_on with | empty => simp | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha]; have hca := hc a (Finset.mem_insert_self a S); have hS0 : 0 ≤ ∑ j ∈ S, c j := Finset.sum_nonneg fun j hj => (hc j (Finset.mem_insert_of_mem hj)).1; nlinarith [ih fun j hj => hc j (Finset.mem_insert_of_mem hj)]
  let c (j : ℕ) : ℝ := (2 : ℝ) ^ (s - j) * ((2 / 3) * (4 : ℝ) ^ (d - s + j) * u ^ 2)
  have hc_bnd : ∀ j ∈ Finset.range (s + 1), 0 ≤ c j ∧ c j ≤ 1 := fun j hj => by have h4 : (4 : ℝ) ^ (d - s + j) ≤ 64 := (pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.mp hj; omega : d - s + j ≤ 3)).trans (by norm_num); have h2 : (2 : ℝ) ^ (s - j) ≤ 8 := (pow_le_pow_right₀ (by norm_num) (by omega : s - j ≤ 3)).trans (by norm_num); have h24 : (2 : ℝ) ^ (s - j) * (4 : ℝ) ^ (d - s + j) ≤ 512 := (mul_le_mul h2 h4 (by positivity) (by norm_num)).trans (by norm_num); have hu2 : u ^ 2 ≤ (1 / 80) ^ 2 := (by nlinarith); exact ⟨by positivity, by dsimp [c]; nlinarith⟩
  have hXge : 1 - ∑ j ∈ Finset.range (s + 1), c j ≤ X := by
    rw [hXeq]; refine (hprod_ge _ c hc_bnd).trans (Finset.prod_le_prod (fun j hj => by linarith [(hc_bnd j hj).2]) fun j hj => ?_)
    have hlt : d - s + j < d + 1 := (by have := Finset.mem_range.mp hj; omega); have h4 : (4 : ℝ) ^ (d - s + j) ≤ 64 := (pow_le_pow_right₀ (by norm_num) (by omega : d - s + j ≤ 3)).trans (by norm_num); have hbase : 0 ≤ 1 - (2 / 3) * (4 : ℝ) ^ (d - s + j) * u ^ 2 := (by nlinarith [sq_nonneg u])
    have hb := one_add_mul_le_pow (a := -((2 / 3) * (4 : ℝ) ^ (d - s + j) * u ^ 2)) (by linarith) (2 ^ (s - j)); exact (by simpa [c, sub_eq_add_neg, mul_neg] using hb : 1 - c j ≤ _).trans (pow_le_pow_left₀ hbase (hq ⟨d - s + j, hlt⟩) _)
  have hsum : ∑ j ∈ Finset.range (s + 1), c j ≤ 80 * u ^ 2 := by have hcoeff0 : ∀ a b : ℕ, a ≤ 3 → b ≤ a → ∑ j ∈ Finset.range (b + 1), (2 : ℝ) ^ (b - j) * (4 : ℝ) ^ (a - b + j) ≤ 120 := fun a b ha hb => (by interval_cases a <;> interval_cases b <;> norm_num [Finset.sum_range_succ]); have heq : ∑ j ∈ Finset.range (s + 1), c j = (∑ j ∈ Finset.range (s + 1), (2 : ℝ) ^ (s - j) * (4 : ℝ) ^ (d - s + j)) * ((2 / 3) * u ^ 2) := (by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring); exact heq.trans_le ((mul_le_mul_of_nonneg_right (hcoeff0 d s hd hs) (by positivity)).trans_eq (by ring))
  linarith [hXge, hXθ, hpur, hsum]
def CoupledBoxData.fixPrefix {d s : ℕ} (hs : s ≤ d) (B : CoupledBoxData d) (Ls : Fin s → ℕ) (hLs : ∀ i, 2 ≤ Ls i) : CoupledBoxData (d - s) where
  Z Y := B.Z fun i => if h : (i : ℕ) < s then Ls ⟨i, h⟩ else Y ⟨i.1 - s, by omega⟩
  symm σ Y hY := by
    let e : Equiv.Perm (Fin (d + 1)) := ⟨fun i => if h : i.1 < s then i else ⟨s + (σ ⟨i.1 - s, by omega⟩).1, by omega⟩, fun i => if h : i.1 < s then i else ⟨s + (σ.symm ⟨i.1 - s, by omega⟩).1, by omega⟩, fun i => Fin.ext (by dsimp; split_ifs with h1 h2 <;> simp_all; omega), fun i => Fin.ext (by dsimp; split_ifs with h1 h2 <;> simp_all; omega)⟩
    have hEq : (fun i : Fin (d + 1) => if h : i.1 < s then Ls ⟨i, h⟩ else (Y ∘ σ) ⟨i.1 - s, by omega⟩) = (fun i : Fin (d + 1) => if h : i.1 < s then Ls ⟨i, h⟩ else Y ⟨i.1 - s, by omega⟩) ∘ e := funext fun i => if h1 : i.1 < s then (by simp [e, h1]) else (by dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]; rw [dif_neg h1, dif_neg h1]; dsimp only; rw [dif_neg (by omega)]; exact congrArg Y (Fin.ext (by simp)))
    rw [hEq]; exact B.symm e _ fun i => by split_ifs with h <;> [exact hLs _; exact hY _]
  spec R hR := by
    obtain ⟨sp, hsp⟩ := B.spec (fun i : Fin d => if h : i.1 < s then Ls ⟨i, h⟩ else R ⟨i.1 - s, by omega⟩) fun i => by split_ifs with h <;> [exact hLs _; exact hR _]
    refine ⟨sp, fun n hn => ?_⟩; have hEq : (fun i : Fin (d + 1) => if h : i.1 < s then Ls ⟨i, h⟩ else Fin.snoc (α := fun _ => ℕ) R n ⟨i.1 - s, by omega⟩) = Fin.snoc (fun i : Fin d => if h : i.1 < s then Ls ⟨i, h⟩ else R ⟨i.1 - s, by omega⟩) n := funext fun i => Fin.lastCases (by rw [dif_neg (by simp; omega), Fin.snoc_last]; convert Fin.snoc_last (α := fun _ => ℕ) n R; rfl) (fun j => by simp only [Fin.snoc_castSucc, Fin.val_castSucc]; split_ifs with h1 <;> [rfl; exact (by rw [show (⟨j.1 - s, by omega⟩ : Fin (d - s + 1)) = (⟨j.1 - s, by omega⟩ : Fin (d - s)).castSucc from Fin.ext rfl, Fin.snoc_castSucc])]) i; rw [hEq]; exact hsp n hn
theorem CoupledBoxData.rectangular_purity_decay : ∀ {d : ℕ}, d ≤ 3 → ∀ (B : CoupledBoxData d) {L₀ : ℕ}, 2 ≤ L₀ → ∀ {u₀ : ℝ}, 0 ≤ u₀ → u₀ < 1 / 80 →
    1 - u₀ ≤ B.purityLast (fun _ => 2 * L₀) L₀ → ∀ (L : Fin d → ℕ), (∀ i, 2 * L₀ ≤ L i) → ∃ k : ℕ, 1 ≤ k ∧ 1 - B.purityLast L (2 ^ k * L₀) ≤ (1 / 80) * (80 * u₀) ^ (2 ^ k) := by
  intro d; induction d using Nat.strong_induction_on with | h d ih =>
    intro hd B L₀ hL₀ u₀ hu0 hu hinit L hL; by_cases hd0 : d = 0
    · subst hd0; have hdrop := B.dimension_drop hd hL₀ hu0 hu.le hinit (le_refl 0) Fin.elim0 fun i => i.elim0; rw [show padWith2m (d := 0) Fin.elim0 (4 * L₀) = L from Subsingleton.elim _ _] at hdrop; exact ⟨1, le_rfl, by norm_num; linarith⟩
    · have hne : (Finset.univ.image L).Nonempty := Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩); let m_min := (Finset.univ.image L).min' hne
      obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image L) hne); have hm_le : ∀ i, m_min ≤ L i := fun i => Finset.min'_le _ _ (Finset.mem_image_of_mem L (Finset.mem_univ i)); have h2L : 2 * L₀ ≤ m_min := (by dsimp [m_min]; rw [← hi₀]; exact hL i₀)
      let k₁ := Nat.log 2 (m_min / L₀); have hdiv : 2 ≤ m_min / L₀ := (Nat.le_div_iff_mul_le (by omega)).mpr h2L; have hk1 : 1 ≤ k₁ := (by decide : 1 = Nat.log 2 2).trans_le (Nat.log_mono_right hdiv)
      have hpow_le : 2 ^ k₁ * L₀ ≤ m_min := (Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self 2 (by omega)); have hpow_gt : m_min < 2 ^ (k₁ + 1) * L₀ := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_pow_succ_log_self (by omega) _)
      have hiter : ∀ t, 1 - (1 / 80) * (80 * u₀) ^ (2 ^ t) ≤ B.purityLast (fun _ => 2 * (2 ^ t * L₀)) (2 ^ t * L₀) := by
        intro t; induction t with | zero => simpa using hinit | succ t iht =>
          set ut := (1 / 80) * (80 * u₀) ^ (2 ^ t); have hut : ut ≤ 1 / 80 := (by have : (80 * u₀) ^ (2 ^ t) ≤ 1 := pow_le_one₀ (by positivity) (by linarith); dsimp [ut]; linarith)
          have hdrop := B.dimension_drop hd (by have := Nat.one_le_two_pow (n := t); nlinarith) (by positivity) hut iht (Nat.zero_le d) Fin.elim0 fun i => i.elim0
          have hpad : padWith2m (d := d) Fin.elim0 (4 * (2 ^ t * L₀)) = fun _ => 2 * (2 ^ (t + 1) * L₀) := funext fun _ => by simp [padWith2m, pow_succ]; ring
          have hu_eq : 80 * ut ^ 2 = (1 / 80) * (80 * u₀) ^ (2 ^ (t + 1)) := (by dsimp [ut]; rw [mul_pow, ← pow_mul, ← pow_succ]; ring); rwa [hpad, hu_eq, show 2 * (2 ^ t * L₀) = 2 ^ (t + 1) * L₀ by rw [pow_succ]; ring] at hdrop
      let L₁ := 2 ^ (k₁ - 1) * L₀; let u₁ := (1 / 80) * (80 * u₀) ^ (2 ^ (k₁ - 1)); have hL1_2 : 2 * L₁ = 2 ^ k₁ * L₀ := (by dsimp [L₁]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]); have hL1_4 : 4 * L₁ = 2 ^ (k₁ + 1) * L₀ := (by rw [show 4 * L₁ = 2 * (2 * L₁) by ring, hL1_2, pow_succ']; ring)
      let S : Finset (Fin d) := Finset.univ.filter fun i => L i ≤ 4 * L₁; have hi0S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩; let s := S.card; have hs1 : 1 ≤ s := Finset.one_le_card.mpr ⟨i₀, hi0S⟩; have hsd : s ≤ d := (by simpa [s] using Finset.card_le_univ S)
      let e1 : Fin s ≃ {x : Fin d // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm; let e2 : Fin (d - s) ≃ {x : Fin d // x ∉ S} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])).symm
      let e : Fin d ≃ Fin d := (finCongr (Nat.add_sub_of_le hsd)).symm.trans (finSumFinEquiv.symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S))))
      have he_lt : ∀ i : Fin d, i.1 < s → e i ∈ S := fun i hi => by have h1 : finSumFinEquiv.symm (Fin.cast (Nat.add_sub_of_le hsd).symm i) = Sum.inl ⟨i.1, hi⟩ := finSumFinEquiv.injective (by simp [finSumFinEquiv_apply_left, Fin.ext_iff]); simp [e, h1]
      have he_ge : ∀ i : Fin d, ¬ i.1 < s → e i ∉ S := fun i hi => by have h1 : finSumFinEquiv.symm (Fin.cast (Nat.add_sub_of_le hsd).symm i) = Sum.inr ⟨i.1 - s, by omega⟩ := finSumFinEquiv.injective (by simp [finSumFinEquiv_apply_right, Fin.ext_iff]; omega); simpa [e, h1] using (e2 ⟨i.1 - s, by omega⟩).2
      let L' := L ∘ e; let Ls : Fin s → ℕ := fun j => L' ⟨j.1, by omega⟩; let Lrest : Fin (d - s) → ℕ := fun j => L' ⟨s + j.1, by omega⟩
      have hLs : ∀ j : Fin s, 2 * L₁ ≤ Ls j ∧ Ls j ≤ 4 * L₁ := fun j => ⟨by have := hm_le (e ⟨j.1, by omega⟩); dsimp [Ls, L']; omega, (Finset.mem_filter.mp (he_lt ⟨j.1, by omega⟩ j.2)).2⟩
      have hLrest : ∀ j : Fin (d - s), 2 * (2 * L₁) ≤ Lrest j := fun j => by have hnot : ¬ L (e ⟨s + j.1, by omega⟩) ≤ 4 * L₁ := fun h => he_ge ⟨s + j.1, by omega⟩ (by simp) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); dsimp [Lrest, L']; omega
      have hu1_lt : u₁ < 1 / 80 := (by have : (80 * u₀) ^ (2 ^ (k₁ - 1)) < 1 := pow_lt_one₀ (by positivity) (by linarith) (by positivity); dsimp [u₁]; linarith)
      have hdrop := B.dimension_drop hd (by have := Nat.one_le_two_pow (n := k₁ - 1); nlinarith) (by positivity) hu1_lt.le (hiter (k₁ - 1)) hsd Ls hLs
      let B' := B.fixPrefix hsd Ls (fun j => by have := (hLs j).1; have := Nat.one_le_two_pow (n := k₁ - 1); nlinarith); have h80 : 80 * u₁ ^ 2 = (1 / 80) * (80 * u₀) ^ (2 ^ k₁) := (by dsimp [u₁]; rw [mul_pow, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hk1]; ring)
      have hinit' : 1 - (1 / 80) * (80 * u₀) ^ (2 ^ k₁) ≤ B'.purityLast (fun _ => 2 * (2 * L₁)) (2 * L₁) := by
        rw [← h80]; convert hdrop using 1; unfold CoupledBoxData.purityLast
        have hbox : ∀ n, (fun i : Fin (d + 1) => if h : i.1 < s then Ls ⟨i, h⟩ else Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (d - s) => 2 * (2 * L₁)) n ⟨i.1 - s, by omega⟩) = Fin.snoc (padWith2m Ls (4 * L₁)) n := fun n => funext fun i => Fin.lastCases (by rw [dif_neg (by simp; omega), Fin.snoc_last]; convert Fin.snoc_last (α := fun _ => ℕ) n (fun _ : Fin (d - s) => 2 * (2 * L₁)); rfl) (fun j => by simp only [Fin.snoc_castSucc, Fin.val_castSucc, padWith2m]; split_ifs with hj <;> [rfl; exact (by rw [show (⟨j.1 - s, by omega⟩ : Fin (d - s + 1)) = (⟨j.1 - s, by omega⟩ : Fin (d - s)).castSucc from Fin.ext rfl, Fin.snoc_castSucc]; ring)]) i
        dsimp [B', CoupledBoxData.fixPrefix]; rw [hbox (2 * (2 * L₁)), hbox (2 * L₁)]
      obtain ⟨k', hk'1, hk'⟩ := ih (d - s) (by omega) (by omega) B' (by have := Nat.one_le_two_pow (n := k₁ - 1); nlinarith) (by positivity) (by have : (80 * u₀) ^ (2 ^ k₁) < 1 := pow_lt_one₀ (by positivity) (by linarith) (by positivity); linarith) hinit' Lrest hLrest
      have hpur_eq : ∀ n, 2 ≤ n → B'.purityLast Lrest n = B.purityLast L n := fun n hn => by
        let e' : Equiv.Perm (Fin (d + 1)) := ⟨Fin.lastCases (Fin.last d) (fun j => (e j).castSucc), Fin.lastCases (Fin.last d) (fun j => (e.symm j).castSucc), fun i => Fin.lastCases (by simp) (fun _ => by simp) i, fun i => Fin.lastCases (by simp) (fun _ => by simp) i⟩
        have hZeq : ∀ m, 2 ≤ m → B'.Z (Fin.snoc Lrest m) = B.Z (Fin.snoc L m) := fun m hm => by
          have h1 : (fun i : Fin (d + 1) => if h : i.1 < s then Ls ⟨i, h⟩ else Fin.snoc (α := fun _ => ℕ) Lrest m ⟨i.1 - s, by omega⟩) = Fin.snoc L m ∘ e' := funext fun i => Fin.lastCases (by dsimp only [Function.comp_apply, e', Equiv.coe_fn_mk]; rw [Fin.lastCases_last, dif_neg (by simp; omega), Fin.snoc_last]; convert Fin.snoc_last (α := fun _ => ℕ) m Lrest; rfl) (fun j => by simp only [Fin.val_castSucc, Function.comp_apply, e', Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.snoc_castSucc]; split_ifs with hj <;> [rfl; exact (by rw [show (⟨j.1 - s, by omega⟩ : Fin (d - s + 1)) = (⟨j.1 - s, by omega⟩ : Fin (d - s)).castSucc from Fin.ext rfl, Fin.snoc_castSucc]; dsimp [Lrest, L']; congr 2; exact Fin.ext (by dsimp only; omega))]) i
          change B.Z _ = _; rw [h1]; exact B.symm e' _ fun i => Fin.lastCases (by simp [hm]) (fun j => by simp; have := hL j; omega) i
        unfold CoupledBoxData.purityLast; rw [hZeq (2 * n) (by omega), hZeq n hn]
      refine ⟨k' + k₁, by omega, ?_⟩; have hscale : 2 ^ k' * (2 * L₁) = 2 ^ (k' + k₁) * L₀ := (by rw [hL1_2, ← mul_assoc, ← pow_add]); have hpow : (80 * ((1 / 80) * (80 * u₀) ^ (2 ^ k₁))) ^ (2 ^ k') = (80 * u₀) ^ (2 ^ (k' + k₁)) := (by rw [show 80 * ((1 / 80) * (80 * u₀) ^ (2 ^ k₁)) = (80 * u₀) ^ (2 ^ k₁) by ring, ← pow_mul, ← pow_add, Nat.add_comm]); rwa [← hpur_eq (2 ^ (k' + k₁) * L₀) (by have := Nat.one_le_two_pow (n := k' + k₁); nlinarith), ← hscale, ← hpow]
theorem CoupledBoxData.uniform_gap_4D (B : CoupledBoxData 3) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u₀ : ℝ} (hu0 : 0 < u₀) (hu : u₀ < 1 / 80) (hinit : 1 - u₀ ≤ B.purityLast (fun _ => 2 * L₀) L₀)
    (L : Fin 3 → ℕ) (hL : ∀ i, 2 * L₀ ≤ L i) (s : PosSpectrum) (hs : ∀ n, 2 ≤ n → B.Z (Fin.snoc L n) = s.Z n) :
    s.lam 1 / s.lam 0 ≤ (80 * u₀) ^ (1 / (L₀ : ℝ)) ∧ s.lam 1 < s.lam 0 ∧ 0 < -Real.log (80 * u₀) / (L₀ : ℝ) ∧ (0 < s.lam 1 → -Real.log (80 * u₀) / (L₀ : ℝ) ≤ -Real.log (s.lam 1 / s.lam 0)) := by
  obtain ⟨k, hk1, hk⟩ := B.rectangular_purity_decay (le_refl 3) hL₀ hu0.le hu hinit L hL; set N := 2 ^ k * L₀; have hN : 2 ≤ N := (by dsimp [N]; have := Nat.one_le_two_pow (n := k); nlinarith); set u := (1 / 80) * (80 * u₀) ^ (2 ^ k)
  have hu_lt : u < 1 / 80 := (by have : (80 * u₀) ^ (2 ^ k) < 1 := pow_lt_one₀ (by positivity) (by linarith) (by positivity); dsimp [u]; linarith); have hP : 1 - u ≤ s.purity N := (by have hEq : B.purityLast L N = s.purity N := (by unfold CoupledBoxData.purityLast PosSpectrum.purity; rw [hs (2 * N) (by omega), hs N hN]); linarith)
  have hrat_pow : (s.lam 1 / s.lam 0) ^ N ≤ (80 * u₀) ^ (2 ^ k) := (s.ratio_pow_le_of_purity (by omega) (by linarith) hP).trans (by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; have h80u : 80 * u = (80 * u₀) ^ (2 ^ k) := (by dsimp [u]; ring); nlinarith [show 0 ≤ u by positivity])
  have hL0R : (0 : ℝ) < L₀ := Nat.cast_pos.mpr (by omega); have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hratio : s.lam 1 / s.lam 0 ≤ (80 * u₀) ^ (1 / (L₀ : ℝ)) := by
    have h := Real.rpow_le_rpow (pow_nonneg (div_nonneg (s.lam_nonneg 1) s.lam0_pos.le) N) hrat_pow (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    rw [← Real.rpow_natCast (s.lam 1 / s.lam 0) N, ← Real.rpow_mul (div_nonneg (s.lam_nonneg 1) s.lam0_pos.le), mul_one_div_cancel hNR.ne', Real.rpow_one, ← Real.rpow_natCast (80 * u₀) (2 ^ k), ← Real.rpow_mul (by positivity)] at h
    rwa [show ((2 ^ k : ℕ) : ℝ) * (1 / (N : ℝ)) = 1 / (L₀ : ℝ) by dsimp [N]; push_cast; field_simp] at h
  have huniq : s.lam 1 < s.lam 0 := (div_lt_one s.lam0_pos).mp (hratio.trans_lt (Real.rpow_lt_one (by positivity) (by linarith) (by positivity))); have hlog_pos : 0 < -Real.log (80 * u₀) / (L₀ : ℝ) := div_pos (neg_pos.mpr (Real.log_neg (by positivity) (by linarith))) hL0R
  refine ⟨hratio, huniq, hlog_pos, fun h1 => ?_⟩; have hlog := Real.log_le_log (div_pos h1 s.lam0_pos) hratio; rw [Real.log_rpow (by positivity)] at hlog; linarith [show -(1 / (L₀ : ℝ) * Real.log (80 * u₀)) = -Real.log (80 * u₀) / (L₀ : ℝ) by ring]
end YMCentre.IR.CoupledPurityDoubling4D
